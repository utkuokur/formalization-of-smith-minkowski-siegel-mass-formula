# Port of the SMS library to Lean v4.36

Source: https://github.com/chlee-0/formalization-of-smith-minkowski-siegel-mass-formula (commit 68f9dd1, Lean v4.30,
Mathlib c5ea0035, Apache-2.0).  Target: Lean v4.36.0 with Mathlib v4.36.0 (fc4f59e5), so that `mass_typeI` can be
used without hypotheses in projects on that Mathlib.

Goal: `lake build SMSFormula.Applications.Unimodular.TypeITotalMass` (1696 modules, about 440k lines), then
`Solution.lean` with `mass_typeI`, then the whole library (`lake build`, 1866 modules, and `Challenge.lean`).

## Method

No compatibility layer: every file is changed to use Mathlib v4.36 as it is.  Each build shows the next layer of
failures; fix them, build again.

Changes of Mathlib met so far, and how the library now follows them:

* `LinearMap.IsOrtho` (two vectors orthogonal for a bilinear map) was removed: write `B x y = 0`.  The Mathlib lemmas
  (`ne_zero_of_not_isOrtho_self`, `isCompl_span_singleton_orthogonal`, `iIsOrtho.not_isOrtho_basis_self_of_nondegenerate`,
  `QuadraticMap.associated_isOrtho`) state `B x x ≠ 0` / `Q.associated x y = 0`.  `QuadraticMap.IsOrtho` still exists.
* `LieRing.ofAssociativeRing` is no longer a global instance.  Files that use the commutator Lie structure of an
  associative ring (matrices) turn it on as Mathlib does: `attribute [local instance 100] LieRing.ofAssociativeRing`
  after the module docstring.
  Added in advance (2026-12-27) to the 270 not-yet-compiled files that mention Lie structures.
* `Matrix.toQuadraticMap'` → `Matrix.toQuadraticForm'`.  Where a simp set listed both names, the rename left a duplicate
  `Matrix.toQuadraticForm', Matrix.toQuadraticForm'`; goals may still show `toQuadraticMap'` (deprecated alias): keep one
  entry as `Matrix.toQuadraticMap'` (restored in advance in 9 not-yet-compiled files, 2026-12-28).
* `Mathlib.CategoryTheory.Monoidal.Cartesian.Grp_` → `Mathlib.CategoryTheory.Monoidal.Cartesian.Grp` (the only missing
  module among the 426 Mathlib modules the library imports).
* `Lean.ofReduceBool` no longer exists (self-test in `StandardAxiomsGuard` removed).
* Changed simp normal forms / lemma shapes: local fixes.  `TensorProduct.piRightHom_tmul` no longer rewrites
  `K ⊗[Q] Matrix ι ι Q`; it holds by `rfl`, so `change` to the computed form instead.
* Deleted deprecated aliases used here, renamed: `*_finset_sum`/`*_finset_prod` → `*_finsetSum`/`*_finsetProd`
  (`continuous_`, `tendsto_`, `integral_`, `integrable_`, `Polynomial.eval_`, `Finsupp.coe_`, `Prime.dvd_..._iff`,
  `Real.finsetProd_rpow`), `ENNReal.coe_finset_prod` → `ENNReal.ofNNReal_finsetProd`, `summable_of_finite_support` →
  `summable_of_hasFiniteSupport`, `multipliable_of_finite_mulSupport` → `multipliable_of_hasFiniteMulSupport`.
* `padicValRat.pow` takes the base, not a nonzero hypothesis.  `Nat.strong_induction_on` names its case `ind`.
* `MonoidAlgebra`/`AddMonoidAlgebra` are structures (no longer `Finsupp`): `AddMonoidAlgebra.single_left_injective`;
  `algHom_ext'` has a second goal on the coefficients (`Subsingleton.elim` when they are the base field).
* `Set.Finite.subset` into `Finite (subtype)`: give the target set explicitly (`(t := {U | ...})`); the unifier no
  longer finds it.  `fun_prop` no longer sees through `Equiv.invFun` of a defined equivalence: give the term.
* `normalize (-1 : ℤ)`: `Int.normalize_of_nonpos`.  Real matrices: `conjTranspose_eq_transpose_of_trivial` instead of
  unfolding `conjTranspose`.
* `PadicInt.ext` is `@[ext]`: `ext i` on `Fin n → ℤ_[p]` already reaches `ℚ_[p]`; drop a following
  `apply PadicInt.ext`; use `funext i` where the `ℤ_[p]` goal is wanted.
* Lemmas moved to files no longer imported transitively: import them (`Mathlib.Data.ZMod.Units` for
  `ZMod.isUnit_intCast_iff_isCoprime`, formerly `coe_int_isUnit_iff_isCoprime`).
* `Finset.prod_le_prod` is now the ordered-monoid lemma; the semiring one (nonnegativity + comparison) is
  `Finset.prod_le_prod₀`.

* `Submonoid.units`, `Submonoid.units_isCompact`: `import Mathlib.Topology.Algebra.Group.Units`.
* `nilradical R` unfolds to `Ideal.radical 0` (not `⊥.radical`): `exact Ideal.radical_isRadical (0 : Ideal R)`.
* Some `Ideal.*comap*` integrality lemmas now take an explicit ring map and integrality proof; with an `Algebra`
  instance use the `*_under_*` form (e.g. `Ideal.isMaximal_under_of_isIntegral_of_isMaximal`).
* `simpa … using h` "type mismatch after simplification" where the goal equals `h` by definition: `exact h` / `rfl`
  (also `ℤ_[p]` vs `↥(PadicInt.subring p)`).  Mathlib itself now writes `simpa … using! h` for this.

* `Measure.map_smul` now takes `(c) (hf : AEMeasurable f μ)` (μ, f implicit); pass the measurability proof.
* `Measure.map f μ` for non-AEMeasurable `f` and `μ ≠ 0` is now `dirac Classical.ofNonempty`, not `0`: statements
  relying on "non-measurable map is 0" can become false; add a measurability/Borel assumption (done once:
  `Coarea.map_smul_eq_smul_of_map_eq` now assumes `[BorelSpace X]`; unused elsewhere).
* A `rfl` membership proof given before the set is known (`Set.indicator_of_mem rfl _`): `(by exact rfl)`.
* `simp [myHom]` for a `def … where` (`→+` etc.) leaves `{ toFun := … } x`: add `myHom_apply … := rfl` and simp with it.

* `Matrix.mul_apply` and `Matrix.neg_apply` are `protected`: plain `mul_apply` (even inside `namespace Matrix`) is the root
  `IsMulApply.mul_apply`, and `simp only [mul_apply]` silently does nothing on `(A * B) i j`: write `Matrix.mul_apply`.
* `HasDerivAt.neg`/`.sub`/`.add` (`@[to_fun]`) now produce `-f`, `f - g`; for `fun x ↦ -f x` use `.fun_neg`/`.fun_sub`.
  `convert` no longer unfolds `∘`: state the `have` in lambda form.
* Elaboration timeouts: `HasDerivAt.comp` unifying `𝕜'` → pass `(𝕜 := ℂ) (𝕜' := ℂ)`; `congr 1` on
  `c * ∑' l, f l = c * ∑' l, g l` → `congrArg (fun t => _ * t) (tsum_congr fun l => ?_)`.
* `simpa using hz` with `hz : z ∈ S` for `def S := {z | …}`: `simpa [S] using hz`.  `if_pos` deprecated: `ite_eq_left h`.
* `simp` keeps `(diagonal d).map f`: rewrite with `Matrix.diagonal_map (map_zero _)`.

* `Matrix ι ι K` into something on `ι → ι → K` (e.g. derivative of `det` via the multilinear map): go through
  `LinearMap.toContinuousLinearMap (ofLinearEquiv K).symm.toLinearMap` and finish with `calc … := rfl` steps,
  not `rw` (`⟨_, continuous_of_finiteDimensional⟩` fails: the expected topology is `instTopologicalSpaceMatrix`).
* `convert … using 1` against `φ.implicitFunction` leaves `toOpenPartialHomeomorph.symm = uncurry implicitFunction`: `rfl`.
* `FiniteDimensional.complete` → `FiniteDimensional.completeSpace`.

* A missing Lie instance cascades: "universe constraint stuck", "instance problem stuck" (`NormedSpace ?m`,
  `BorelSpace ?m`) errors in a file using Lie subalgebras usually vanish once the Lie instance line is added.
* `Submodule.topologicalAddGroup` → `Submodule.isTopologicalAddGroup`.

* `fin_cases a <;> decide` on `a : ZMod n` fails (cases come out as `Fin n` terms; the `ZMod` `Decidable` instance no
  longer matches): `revert a; decide`.
* `HasDerivAt.inv` is `@[to_fun]` too: for `fun x ↦ (c x)⁻¹` use `.fun_inv`.
* `Int.cast_pos.mp (by simpa … using h)`: target type unknown inside `by`; use `Int.cast_pos.mp h`.

* `ℤ_[p]` is the subtype of `PadicInt.subring p`: anonymous constructors `⟨x, proof⟩` need `x ∈ PadicInt.subring p`;
  start the proof with `rw [PadicInt.mem_subring_iff, …]` (`Iff.rfl` to `‖x‖ ≤ 1`).
* `Field.absoluteGaloisGroup K` is a `def`: passing its subgroups where `Subgroup Gal(K̄/K)` is expected breaks `rw`
  (implicit-transparency check); use the lemmas as terms (`(IntermediateField.mem_fixedField_iff _ _).mp hx`, …).
* simp-set additions now needed: `ZMod.val_one`; `Rat.cast_mul, Rat.cast_pow` (casts into `ℚ_[p]`);
  `LinearEquiv.coe_coe, ContinuousLinearEquiv.coe_toLinearEquiv` (for `⇑↑↑e`).
* `Measure.map_smul` for `toLin' M`: `(toLin' M).continuous_of_finiteDimensional.aemeasurable`.

* `def … where` linear map into `Matrix` with `toFun c i j := …`: write `toFun c := Matrix.of fun i j => …`, add
  `_apply … := rfl`, simp with it.
* Subtype-like type behind a `def` (`IsometryGroup`): `simp` no longer closes `⟨↑U, _⟩ = U`: append `rfl`.
* `congr 1` timing out on products (`‖a‖ * ‖b‖ = ‖c‖ * ‖d‖`): `refine congrArg₂ (· * ·) ?_ ?_`.
* Membership in `Finset.univ.filter …` behind a `def`: `simp only [def, Finset.mem_filter, Finset.mem_univ, true_and]`.
* `ext i j` on `Matrix _ _ ℤ_[p]` also goes on to `ℚ_[p]`: `ext i j : 1`.
* `simpa` failing between `0` and `fun i => 0`, or between `((2 : ℕ) : ZMod m)` and `2`: `simp only […]`/`rw
  [Nat.cast_ofNat] at h`, then `exact`.

* `simpa` normalises `h` to `a + -b` while the goal has `a - b`: add `← sub_eq_add_neg`.
* Goal is a subtype coercion equal to `h` only by definition after simplifying `h`: `have h' : <plain> := by simpa using h;
  exact h'`.

* `push_neg`/`push Not` turns `¬Even` into `Odd` on `ℤ` itself (drop `Int.not_even_iff_odd.mp`); `push_neg` is
  deprecated for `push Not`.
* `simp` rewrites `⟨n, h⟩.succ` to `⟨n + 1, _⟩` (`Fin.succ_mk`): add `-Fin.succ_mk` where a lemma about `n'.succ` must match.
* `dsimp [d]` makes no progress on `def d … : Matrix … := fun i j => …`: add `d_apply … := rfl`, simp with it.

* `simp` no longer turns `(List.map f (List.finRange n)).sum` into `∑ i, f i`: `rw [Fin.sum_univ_def]` (`Fin.prod_univ_def`).
* `simpa` turns `x ^ (-(Int.negSucc k))` into `x ^ ((k:ℤ)+1)`: `rw [Int.neg_negSucc, zpow_natCast]`, then `exact`.
* `↥L` vs `↥L.toSubmodule` (Lie subalgebra) are no longer identified by `simpa`/`infer_instance`: chain with `.trans`
  under `exact`; pass local instances (e.g. a `BorelSpace` with the subtype topology) explicitly with `@`.

* `simpa … using! h` (used in Mathlib v4.36): when `h` and the simplified goal agree only by definition (`0` vs
  `fun i => 0`, a Lie subalgebra vs its `.toSubmodule`).  Reason: in Lean 4.36 `simpa … using e` compares with the goal
  up to reducible definitions only (`Init/Tactics.lean`); `using!` also unfolds ordinary definitions.  simp does not
  unfold a def whose body is `fun x ↦ …` given as a simp argument: `exact` when the result is definitional.
* `simp [e]` cannot reduce `.symm` of a `≃ₜ`/`≃` defined with `where`: if the coercion is `rfl`, `exact h`.

* `simp [e]` for `def e : α ↪ β := ⟨f, _⟩` leaves `{ toFun := f, … } x`: add `e_apply … := rfl`, simp with it.
* `simp [defn, Finset.prod_union h]` may first fold the union back to `S`: `unfold defn; exact Finset.prod_union h`.
* `congr 1` timing out on `(∏ …)⁻¹ = (∏ …)⁻¹`: `refine congrArg (·⁻¹) (Finset.prod_congr rfl ?_)`.
* `𝓝 x ⊓ 𝓟 s` is no longer folded into `𝓝[s] x` by `simpa`: use `nhdsWithin_le_nhds (s := S)` explicitly.
* `((1 : ℝ) : ℂ)`: add `Complex.ofReal_one`.  "No goals to be solved": delete the now-superfluous closing tactic.

* `HasFDerivAt.mul'` (strict/within versions too) is `@[to_fun]`: for `fun y ↦ f y * g y` use `.fun_mul'`.
* Integer power `x ^ (↑a * ↑b)` vs `x ^ (a * b)`: helper `hsum : … = ((a * b : ℕ) : ℤ)`, `rw [hsum, zpow_natCast]`
  (`← Nat.cast_mul` in simp loops).
* `convert h using 1` leaving only instance equalities: try `exact h`, or `convert!`.

* New Mathlib definitions can clash with library ones of the same name and meaning
  (`Matrix.GeneralLinearGroup.reindex`, ring now explicit): delete the library one, use Mathlib's, add the argument.
* `continuous_finset_prod` → `continuous_finsetProd`, `tendsto_finset_prod` → `tendsto_finsetProd`.

* `deriving Fintype` fails for enumeration types (Mathlib's generated proof hits the stricter check): derive
  `DecidableEq` only and write the `Fintype` instance by hand (`elems := ⟨[...], by decide⟩; complete x := by cases x <;> decide`).
* After `simp [d]` unfolds a list `def` inside `l.get i` with `i : Fin (d …).length` the term is ill-typed: first
  `rw [List.get_eq_getElem]` (and `diagonal_apply`/`one_apply`), then simp.
* `(M.map f).submatrix e e` vs `(M.submatrix e e).map f`: add `Matrix.submatrix_map`.

* `convert … using n` may leave an extra goal that holds by definition (e.g. an unfolded recursive definition
  against its defining expression), which v4.30 closed itself: `· rfl`.

* `Nat.factorization_prod_pow_eq_self (hn : n ≠ 0)` → `Nat.prod_factorization_pow_eq_self hn` (the old name is now
  a different lemma; renamed library-wide).  `Nat.coprime_div_gcd_of_squarefree`, `Nat.multiplicity_eq_factorization`
  lost their `≠ 0` argument.  `rw [padicValInt]` now gives `multiplicity p z.natAbs` directly (`padicValNat_def'`
  deprecated: `Nat.padicValNat_def`).
* `cᵀ.map f` vs `(c.map f)ᵀ`: add `Matrix.transpose_map`.  `Function.Embedding.coeFn_mk` no longer fires on `⟨f, _⟩ x`
  coming from a `def`: `exact`.

* `simp` no longer decides small `ZMod n` literal (dis)equalities (`(1 : ZMod 8) = 0`): pass `show (2 : ZMod 4) ≠ 0
  by decide`, or `rw [ite_eq_right (by decide)] at h`; for a `def f : ZMod 4 → ZMod 8` add `f 1 = 1 := by decide`.
* `rw [show … by rfl]` no longer closes a goal needing computation (`match k % 4 with …`): append `rfl`.

* `MeasureTheory.Measure.smul_apply` deprecated: plain `smul_apply`.  Import `Mathlib.Data.Sym.Sym2.Order` →
  `Mathlib.Order.Sym2`.
* `simpa only [show a = b by omega] using h` for `Fin` sizes equal by definition: `exact h`.

* `simpa` no longer identifies `f ∘ g` with `fun i => f (g i)`, nor a `def` with its body: `simp only […] at h ⊢;
  exact h`.

* `Measurable.ennreal_tsum` (`'`, `nnreal_tsum`, `AEMeasurable.ennreal_tsum`) removed: `Measurable.tsum` /
  `AEMeasurable.tsum` (`Mathlib.MeasureTheory.Constructions.Polish.Basic`).
* `simpa` no longer turns a subgroup action `g • x` into `↑g * x`: `exact` (or `Subgroup.smul_def`).

* `Finset` `diff` → `sdiff` in lemma names: `sum_eq_add_sum_diff_singleton(_of_mem)` →
  `sum_eq_add_sum_sdiff_singleton(_of_mem)` (no alias), `prod_…` likewise (deprecated alias), `prod_inter_mul_prod_diff`
  → `prod_inter_mul_prod_sdiff`.
* `simp` turns `(diagonal ![a, b]).map f` into `diagonal (fun m => f (![a, b] m))`, not `diagonal ![f a, f b]`: prove
  `have : (diagonal v).map f = diagonal ![…] := by rw [Matrix.diagonal_map (map_zero _)]; congr 1; ext m; fin_cases m <;> simp`.

* `Measurable.inv` is `@[to_fun]`: for `fun x ↦ (f x)⁻¹` use `Measurable.fun_inv`.  `nnnorm_eq_zero` → `nnNorm_eq_zero`.
* `simpa [defs] using h` with the goal a bare `def` constant (`Measurable myDef`): `simp only […] at h; exact h`.

* `padicValNat` lemmas deprecated for `multiplicity` (2026-10-28); `padicValRat.of_nat` now gives `multiplicity p n`:
  `padicValNat.self` → `Nat.multiplicity_self`, `padicValNat_primes` → `multiplicity_primes`, `padicValNat.mul/pow/div…`
  → `Nat.multiplicity_mul/pow/div…`.
* `simpa` no longer turns a `ℤ_[p]` norm/cast into the `ℚ_[p]` form: `rw [← PadicInt.coe_sub, ← PadicInt.norm_def]`
  (`PadicInt.coe_natCast`), then `exact`.

* `Continuous.smul` is `@[to_fun]`: for `fun x ↦ f x • g x` use `.fun_smul`.  `convert h using 1` on `Continuous`
  leaving type/instance/function HEqs: `refine h.congr fun x => ?_`.
* `let M : Matrix … := fun _ _ => r` blocks simp/`det_fin_one`: `Matrix.of fun _ _ => r`.  Reason: simp lemmas with a `Matrix`
  argument (`fromBlocks_apply₂₂`, `sub_apply`) do not fire on a bare `fun i j => …`, whose type `ι → ι → K` is not
  `Matrix` at reducible transparency.

* `(fun r => g r) ∘ f` vs `fun x => g (f x)` in `simpa`: add `Function.comp_def` (or `exact`).

* Lean 4.36 rejects an `instance` with an explicit argument instance search cannot supply (e.g. `(hF : F.IsSymm)`):
  "This instance has 1 argument that cannot be inferred".  It never worked as an instance (uses pass the arguments):
  change `instance` to `theorem` (Prop classes; name and type unchanged).  Likely more in
  `SpecialOrthogonalRealDifferential{Invariance,Unimodular,Haar}`, `AdelicGaussianFiberOrbitalComparison`.

* `adicCompletion K v` is a structure (`ofCompletion`/`toCompletion`, `@[ext]`): `ext` on matrices/finite adeles goes
  one level deeper; limit the depth (`ext i j v : 2`, `ext i j : 1`).
* A statement `let ev : … := RestrictedProduct.evalRingHom …; …` breaks under `dsimp only` (ill-typed at implicit
  transparency): `intro ev`; take hypotheses from such lemmas with `exact`.
* `show T from e` inside a statement becomes `have this := e; this` after `rw`: restate it in a local `have … := by
  exact lemma`.
* `IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace` takes the group explicitly (`_`);
  `Subgroup.instMulAction` is anonymous (`inferInstance`); `Measure.measure_preimage_of_map_eq_self` takes
  `(hfm : AEMeasurable f μ)` before the set.
* `⇑PadicInt.Coe.ringHom ∘ Int.cast` no longer simplifies to `Int.cast`: `have hc : … = (Int.cast : ℤ → ℚ_[p]) := by
  funext z; simp`.  Moving a statement with `[Fact (Nat.Prime p)]` along `pv = p`: `have key : ∀ r [Fact r.Prime],
  r = p → P r → P p := by rintro r _ rfl h; exact h`.  `↑(primesEquiv (primesEquiv.symm q))`: `change`, then
  `rw [Equiv.apply_symm_apply]`.  `map_intCast ev _` closes `ev ↑z = ↑z`.

* `simpa only [hfun] using h` with `hfun` stated via `let` names and `h` containing their expansions: `rw [← hfun]`,
  then `exact h`.  `Measure.infinitePi_map_piCongrLeft` where `μ ↑(e.symm i)` must become `μ ↑↑i`: `exact` (after
  `rw [← Measure.infinitePi_eq_pi]` where needed).

* A failing `def … := by` body makes later `rfl`/`change` steps that unfold it fail too: fix the `def` first.
* `Matrix.det_zero` takes `[Nonempty n]` as an instance.  `SetLike.setOf_mem_eq` → `SetLike.setOfPred_mem_eq`.
* `rw` with a lemma about `(A * B) i j` on a `GL` field `val i j := …` (not type-correct at implicit transparency):
  `refine (lemma …).trans ?_`.  No simp lemma for `((2 : ℤ_[p]) : ℚ_[p]) = 2`: `simpa … using!` or `show … from rfl`.

* `MonoidHom.restrict f S` (domain only) → `MonoidHom.domRestrict` (deprecated 2026-07-19 with `restrict_apply`,
  `restrictHom`…); `MonoidHom.restrict` now restricts domain and codomain and takes a `Set.MapsTo` proof.
* `Module.Basis.repr_reindex` gives `Finsupp.equivMapDomain e`: simp with `Finsupp.equivMapDomain_apply`.
* `⇑(Int.castRingHom ℚ)` in `h` vs `Int.cast` in the goal: `simp only […] at h; exact h` (`Int.coe_castRingHom` turns
  the map into a lambda before `Matrix.map_mul` fires).
* `rw [eq]` where a hypothesis's type depends on the rewritten term (motive not type correct): `simp only [eq]`, `exact`.

* `simpa` no longer unfolds membership in a `PositiveCompacts` defined with `where` (`PositiveCompacts.Icc01`): add
  the definition to the simp set.

* `isMulLeftInvariant_smul` (for `c • μ`) needs `[MeasurableConstSMul G G]`; on dependent products of subgroups the
  instance search times out: prove `⟨fun g ↦ by rw [Measure.map_smul _ (measurable_const_mul g).aemeasurable,
  map_mul_left_eq_self]⟩` with local `MeasurableMul` of the factors.

* Membership in `def S := T.toAddSubgroup` vs in `T`: `rw […]`, then `exact h`.  `(fun x => x) ⁻¹' s` left over:
  add `Set.preimage_id'`.  `Ideal.Quotient.liftₐ … (Ideal.Quotient.mk I x)` no longer reduced by simp: `change`, then
  `exact` the evaluation lemma.  `LinearMap.baseChange_eq_ltensor` → `baseChange_eq_lTensor`.

* `Rat.HeightOneSpectrum.primesEquiv` lands in `Nat.Primes` (a `def` for `{p // p.Prime}`): terms mixing the two
  fail the `rw`/`simp` type check silently; apply lemmas as terms (`refine (Finset.mem_map (f := …)).trans ?_`).
* `simpa` no longer identifies `h.toEquiv` with `↑h` for `h : _ ≃o _`: `rw […] at h; exact h`.

* `Ideal.Quotient.mk I (MvPolynomial.C x)` vs `algebraMap R (A ⧸ I) x`: `simp only [← MvPolynomial.algebraMap_eq,
  Ideal.Quotient.mk_algebraMap] at h`.  `rw` on `fromBlocks` with a block written `fun _ _ => a`: `refine (lemma …
  (Matrix.of fun _ _ => a)).trans ?_`.

* Lemmas for general `p` at `p = 2` give `((2 : ℕ) : ℤ_[2]) ^ k` (e.g. `PadicInt.ker_toZModPow`): add `Nat.cast_ofNat`.
* Iff lemmas whose proof argument fits only by definition (`L.form_symm.map _` for `rationalFormMatrix.IsSymm`) fail in
  `rw`/`simp`: apply as a term with explicit arguments (`(lemma … X).mp h`).

* Set literal starting with a nested type ascription, `{((x : ℕ) : T) ^ e}`, no longer parses (read as binder
  notation: "expected '|'", `∃ᵉ` errors): avoid writing it (`rw [lemma] at h`), or write `{(↑x : T) ^ e}` (untested).
* `primesEquiv (primesEquiv.symm ⟨↑pp, _⟩)` with a `{p // p.Prime}` argument: `(primesEquiv.apply_symm_apply _).trans
  (Subtype.ext rfl)`.

* `isDefEq` timeout on a term proof of `Continuous ⇑(χ.compAddMonoidHom f)`: `change Continuous fun a => χ (<f a>)`,
  then `exact` the same term.

* "maximum recursion depth" on `exact h` where goal and `h` differ by a `def` unfolding to the same term
  (`Classical.choose`): `convert h using 2; rfl`.  `H.index = m`: `rw [AddSubgroup.index]` (`Subgroup.index`) first.

* `AddMonoidAlgebra`/`MonoidAlgebra` structures: `x.coeff.support`, `x.coeff m` for the old `x.support`, `x m`;
  wrap a `Finsupp` with `AddMonoidAlgebra.ofCoeff f`; simp `AddMonoidAlgebra.coeff_single`; `lift_apply` gives
  `f.coeff.sum fun a b => b • F (.ofAdd a)`.  `BoundedContinuousFunction.coe_sum`/`coe_smul` → `FunLike.coe_sum`/`coe_smul`.
  (Forced statement change: `rationalAdeleFourierCharAlgHom_apply` now uses `.coeff`; same meaning, used in its file only.)

* Algebra unit `1` in `A ⊗[R] B` vs `1 ⊗ₜ 1` after simp: `exact` the lemma (equal by definition).

* `Equiv.setCongr (h : s = t)` → `Set.equivOfEq h` (`Equiv.setCongr` now maps `α ≃ β` to `Set α ≃ Set β`);
  `Set.restrict` → `Set.domRestrict`, `continuousOn_iff_continuous_restrict` → `…_domRestrict`.
* `Matrix.updateRow` is `of (Function.update M i b)`: simp with `Matrix.updateRow_apply`, not the definition.
* `Continuous.clm_comp_const` (normed bilinear operators) needs `IsNormableSpace 𝕜 F'`; for (products of) matrix
  subspaces: `have : IsNormableSpace ℝ S := ⟨⟨normSeminorm ℝ _, norm_withSeminorms ℝ _⟩⟩`.
* whnf heartbeat timeout where a composition equals a definition only by unfolding: prove `hfun : f = g ∘ eL` first
  (`funext; unfold; rw [rfl-lemma]`), `rw [hfun]`, `exact`.

* `AddEquiv.toAdditive_toMultiplicative` → `AddEquiv.additiveMultiplicative G` (type explicit; `MulEquiv.…` alike).
  `natDegree_X_pow_sub_C` takes `a` explicitly.
* An instance on an `abbrev` of a structure with instance arguments (`GroupLike R A`) found directly but not inside
  a larger search: name it once, `instance … := inferInstance` (done for `RationalMuTwoCharacterGroup` in
  `RationalCliffordSpinKernelCharacterCoefficient`; its natural home is `RationalMuTwoCoordinateHopf`).

* `match_scalars` no longer leaves `* 1` factors (drop the following `simp only [mul_one]`).
* Entry of `M.map f` with `M`'s type behind a `def` (`ZMod ↑(primePowModulus p k)`) and `f` typed with the unfolded
  form: `have … := congrFun (congrFun h i) j` stating the entry equation.
* `convert h using 1 <;> congr 1 <;> funext` on Bochner integrals times out: `(integral_congr_ae (ae_of_all _ fun x =>
  ?_)).trans (h.trans (integral_congr_ae (ae_of_all _ fun x => ?_)))`.

* Unifying `↑(abbrevX args).source` with `↑(underlyingDef args').source` can time out although `rfl` is quick: spell
  the term with the same head constant as the types it must match.  `calc` "failed to synthesize Trans Eq Eq" across
  types equal only by definition: `(h₁).trans h₂`.  `convert heq using 1; congr 1` on integrals timing out:
  `refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) heq`.
* Diagnosing "timeout at whnf" for a whole declaration: temporary `set_option profiler true in` + `lake env lean`.

* `simp [f]` no longer unfolds a def applied to fewer arguments than it takes (`ContDiffOn 𝕜 n (f a b) s`): `exact`.
* `fromBlocks A B C (fun _ _ => a) (Sum.inr i) (Sum.inr j)`: add `Matrix.fromBlocks, Matrix.of_apply` to simp.
  `Matrix.toQuadraticMap'` is a deprecated alias distinct from `toQuadraticForm'`: `simp [Matrix.toQuadraticMap']`.
* `polarBilin x y = 0 ↔ associated x y = 0`: `rw [isOrtho_polarBilin]; simp` (simp turns `associated … = 0` into `IsOrtho`).
* `simp only [hval]` no longer rewrites `↑(u⁻¹)` like `u.inv_val`: `(congrArg (· * A) hval).trans (Units.inv_mul _)`.
* `refine Matrix.ext fun i j => ?_` as an alternative to `ext i j : 1`.

* `ContinuousLinearEquiv.ofEq` no longer exists: `(LinearEquiv.ofEq _ _ h).toContinuousLinearEquiv` (finite dimension).

* Simp lemmas for a plain function don't fire on the bundled `→*`/`→+*` built from it: unfold the hom and add
  `MonoidHom.coe_mk, OneHom.coe_mk` (`RingHom.coe_mk`).  `(0 : Matrix …).map f = 0`: `Matrix.map_zero _ (map_zero _)`.
  `1 ⊗ₜ 1` back to `1`: `← Algebra.TensorProduct.one_def`.  `e.symm (e y)` inside a bundled `RingHom`: unfold with
  `simp only`, then `erw [LinearEquiv.symm_apply_apply]`.

* A file-wide `set_option backward.isDefEq.respectTransparency false` inherited from v4.30 can make instance search
  time out on v4.36 (`DistribSMul` on `MvPolynomial … ⧸ Ideal.span …`, `map_mul _` fields, `TensorProduct` abbrevs):
  remove it first, before heartbeat or instance work (CanonicalTensorWitness: 101 errors → 3).  Still file-wide in:
  AdelicProperFinitePresentationContDiff.lean AdelicProperFinitePresentation.lean PadicCayleyTranslatedChartOverlapDifferential.lean.

* `exact h` accepted by the elaborator but "(kernel) deterministic timeout" when the match needs unfolding two copies of
  a big definition (`codRestrict`/`domRestrict` homs): chain the `rfl` simp lemmas instead (`simp`, then `exact (…_apply
  …).symm`).

* `hg.comp x hf` whnf timeout when `hf` is about `g₁ ∘ g₂` and `hg` is at `g₁ (g₂ x)`: give the inner function,
  `HasFDerivAt.comp (f := fun z => g₁ (g₂ z)) x hg hf`.  `HasFDerivAt` results from normed lemmas carry
  `NormedAddCommGroup.toAddCommGroup` while statements carry `Submodule.addCommGroup`: `exact`, not `simpa`.

* A declaration running for minutes and OOM-killed without errors may be stuck in the KERNEL check (test only with a
  temporary `set_option debug.skipKernelTC true in`): make the two types syntactically equal.  A lemma stating the
  unfolded body of a `def` Prop (inline instance proofs) vs the `def` (`_proof_n` auxiliaries): private helper whose
  conclusion is the `def`, proved by the anonymous constructor.  `x.1` for `let x := ⟨P, _⟩` vs `P` inside big
  Clifford/tensor products: `have hx : x.1 = P := rfl; rw [← hx] at h`.

* `AddMonoidAlgebra.induction_on` / `MonoidAlgebra.induction_on` cases are `of`/`add`/`smul` (were `hM`/`hadd`/`hsmul`).
  `coe_nnnorm` → `coe_nnNorm`, `nnnorm_pow` → `nnNorm_pow`.

* `ContinuousLinearMap.coe_comp` is now about functions (`⇑(h ∘SL f) = h ∘ f`; `coe_comp'` deprecated); the `→ₗ`
  version is `ContinuousLinearMap.toLinearMap_comp`.  `Real.fourier_real_eq` is stated for `𝓕 f w`: `rw
  [Fourier.fourierIntegral_def]` first.  Real symmetric from Hermitian: `hA.isHermitian.isSymm`.

* Goal `comap f (comap g m) ≤ m'` where `simpa [Function.comp_def]` fails: `rw [MeasurableSpace.comap_comp]`, then `exact`.

* `hasDerivAt_tsum_of_isPreconnected` (and relatives) whnf timeout: pass `(𝕜 := ℂ) (F := ℂ) (t := t) (g := fun n z ↦ …)
  (g' := fun n z ↦ …)`.  `measure_mono_null (fun x hx ↦ …) h` ("expected `s ⊆ ?m`"): `refine measure_mono_null ?_ h`.

* "failed to synthesize `AddCommGroup (TensorProduct R ↥S N)`" for a subalgebra `S` over an `abbrev` quotient ring
  (found alone, not inside the bigger search): `letI : AddCommGroup S := inferInstance` just before.
  `Set.Subset.trans (fun x hx … => …) h` with the middle set unknown: `refine Set.Subset.trans ?_ h`.

* Inherited per-declaration `set_option backward.isDefEq.respectTransparency false in` can also cause `isDefEq`
  timeouts in `exact`/`rw`: remove it first.  `let r := MeasurableEquiv.piCongrLeft X e.symm` has a domain typed with
  `X ↑(e.symm b)`; instances on it (`SFinite (infinitePi …)`) are not found: give the `let` an explicit `≃ᵐ` type in
  plain form.  `infinitePi_map_piCongrLeft` vs a goal: `have h := …; rw [Measure.infinitePi_eq_pi (μ := …)] at h; exact h`.

* Max recursion matching `(M⁻¹).det` from `PosDef.inv.det_pos` on concrete `Fin k` real matrices
  (`Field.toCommRing Real.instField` vs `Real.commRing`): `rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']`, then
  `inv_pos.2 hM.det_pos` (also expected in `RationalLatticeGaussColumnEuclid`:335).  `div_pos h (by positivity)` on a
  set-membership goal: type-ascribe the `by positivity`.  `congr 1` timing out on `f a = f' b` with `f` a `let`:
  `refine congrArg f ?_`.

* `AddSubgroup` with `carrier := {t | P t}`: `simpa` no longer identifies `a ∈ {t | P t}` with `P a`: add
  `Set.mem_setOf_eq`.  `UpperHalfPlane` is a structure: `rw [UpperHalfPlane.coe_mk z hz]` (explicit arguments).

* `AddMonoidAlgebra.module` → `AddMonoidAlgebra.instModule` (`MonoidAlgebra.instModule`).  simp leaves `Algebra.ofId R A r`:
  add `Algebra.ofId_apply`.  `HopfAlgebra` fields built from a `letI : HopfAlgebraStruct` vs an `AlgHom` equation: `exact h`.

* `simp` leaves `(Matrix.map 1 f)`: `Matrix.map_one _ (map_zero _) (map_one _)`.  whnf timeout at a declaration header
  can be `congr 1` on `c * g a = c * g b`: `refine congrArg (fun t => c * g t) ?_`.

* `linarith` fails when hypotheses mix a deprecated alias and the new name of a definition (`ZetaAsymptotics.term_tsum`
  vs `termTSum`): use the new name.  `det ↑(e.symm ∘L D ∘L e) = det ↑D`: `refine Eq.trans (congrArg LinearMap.det
  (LinearMap.ext fun v => rfl)) (LinearMap.det_conj D e.symm.toLinearEquiv)`.

* `Matrix.map_smul` is protected (explicit `hf`): `rw [Matrix.map_smul' _ _ _ (map_mul f), map_ofNat]`.
  `Continuous.inv₀ (by fun_prop)` on `(1 + u^2)⁻¹` may pick up Real internals: give `(f := fun u => …)`.
  `convert h using 1` for `HasDerivAt (myDef s) …`: `h.congr_deriv`.
* `CommRing (V.negOneInvariantSubalgebra ⊗[ℚ] K)` not found (quotient-ring abbrev again): `local instance : CommRing
  (V.C ⊗[ℚ] Qbar) := Algebra.TensorProduct.instCommRing (R := ℚ) (A := V.C) (B := Qbar)`.  Generic defs `{D}
  [CommRing D] [Algebra ℚ D]` applied to subalgebra types: pass `(D := V.C)` explicitly.  This also cures whnf/isDefEq
  timeouts of `Algebra.TensorProduct.rightTensorPoint (R := ℚ) (D := V.C) (K := Qbar)` (no local instances needed).
* `x ∈ e.source` from `e.symm.map_source`: add `OpenPartialHomeomorph.symm_target`.  GL `↑(a * b) = ↑1` vs `↑a * ↑b = 1`:
  `Units.val_mul, Units.val_one`.  `(M - 1) i j` vs `M i j - 1 i j`: `Matrix.sub_apply`.

* `Measure.isProbabilityMeasure_map hf` removed: `IsProbabilityMeasure (map f μ)` is now an instance without a
  measurability hypothesis (`inferInstance`).  (Applied in advance library-wide on 2026-12-29, together with
  `Measurable.ennreal_tsum` → `Measurable.tsum` (+ import Polish.Basic) and `Subgroup.instMulAction` → `inferInstance`,
  after a Lean scan of all qualified names in the not-yet-compiled files; the scan found no other removed names.)
* Final clean-up item (not urgent, triggers a full rebuild): the library imports deprecated Mathlib modules
  (e.g. `Mathlib.Data.Complex.Basic` → `Mathlib.Basic.Complex.Basic`; warnings only).

* `simpa only [ENNReal.smul_def]` leaves `(↑c : ℝ≥0∞) • a` vs `↑c * a`: add `smul_eq_mul`.  `algebraMap ℚ ℝ q` vs `(q : ℝ)`
  after `Matrix.diagonal_map`: `rw [...] at h; exact h`.  simp lemmas are stated for `domRestrict`: write `.domRestrict`.
* `simpa` "type mismatch" with identical-looking types from two equal-by-definition `MeasurableSpace` instances
  (library `skewAdjointRealMeasurableSpace` vs file-local `borel _`): `rw [eq] at h; exact h`.

* `continuous_mul_right` → `continuous_mul_const` (alias removed; replaced in advance library-wide 2026-12-28, after a
  scan of all old-Mathlib declaration names, deprecated or not, that are gone: no other hits).  `calc` "Trans Eq Eq" at a last step whose type
  differs by definition: `refine Eq.trans ?_ (last step)` first, then the rest of the calc.

* `algebraMap ℚ ℝ q` vs `↑q` left by `simpa only`: add `eq_ratCast`.  `Continuous.div` (group with zero) now yields
  `Continuous (f / g)`: `apply Continuous.div` on a lambda goal leaves a garbled `≠ 0` goal (reals unfolded to Cauchy
  sequences): use `Continuous.div₀`.  `Continuous.sub`, `HasFDerivAt.sub`, `HasFDerivWithinAt.smul` are `@[to_fun]`:
  `.fun_sub`/`.fun_smul`; `(…).congr_fderiv ?_` instead of `convert … using 1`.  On `EuclideanSpace`, statements carry
  `WithLp.instAddCommGroup`, lemma results `PiLp.normedAddCommGroup…`: `exact`, not `simpa`.

* `IsPrimitiveRoot.card_rootsOfUnity` now states `Nat.card (rootsOfUnity k R) = k` (no `Fintype ↥(rootsOfUnity 2 ℚ_[p])`):
  drop `rw [Nat.card_eq_fintype_card]`.  `Measure.map_smul` inside `simp only` cannot discharge its new `hf`: take it
  out of the simp set and finish with `exact (Measure.map_smul _ hf).symm`.  `rw [Measure.restrict_apply ht]` failing
  (motive): `refine (Measure.restrict_apply ht).trans ?_`.  Goals with `↑(primesEquiv v)`: `simp only [Set.mem_preimage,
  Set.mem_image]` makes no progress; `rintro`/`⟨⟩` work by definition.  `AlgHom.fst/snd ℚ A B x` is not reduced to
  `x.1`/`x.2` on `RationalAdele`, nor `↑(F.comp φ)` matched with `(↑F).comp ↑φ`: `simpa … using! h`.

* Equations between continuous linear maps (`c • D + op b • (T ∘SL D) = 0`, `D` a `let`) are not type-correct at
  implicit transparency; simp/rw do nothing on `(c • L) q` or `0 q`: state the evaluated equation directly,
  `have : c * D q + T (D q) * b = 0 := congrArg (fun L => L q) h`.  Bare `rw [add_comm]` may rewrite the `n + 1` inside
  matrix types (motive not type correct): `(add_comm _ _).trans h`.  simp no longer reduces
  `PiLp.continuousLinearEquiv 2 ℝ _ (WithLp.toLp 2 x)`: `rfl`.  `convert … using 1` whose first goals are now
  topology-instance goals (bullets then hit the wrong goals): prove `hfun : f = g := by funext …`, `rw [hfun]`.
  `ContinuousLinearMap.add_apply/smul_apply/zero_apply` are deprecated for the root `add_apply`, … (warnings only).

* "Mixed" terms: a value of type T₁ used where T₂ is expected, T₁ = T₂ only after unfolding a plain def
  (`V.RealSpecialOrthogonalGroup` vs `specialFormPreservingMatrixSubgroup (V.pairingMatrix.map …)`,
  `specialOrthogonalMappedFormMatrix K` vs `pairingMatrix.map (algebraMap ℚ K)`): every `rw`/`simp` lemma instantiating
  such an argument fails.  If the lemma is rfl, drop the `rw` (`OpenPartialHomeomorph.trans_source/target`: use
  `h.1`/`h.2`; `trans_apply`: `exact congrArg e' …`); else use it as a term (`refine (lemma … _).trans ?_`,
  `congrArg (fun K : T₂ ↦ …) lemma`, `Set.mem_of_eq_of_mem`).  `IsOpenEmbedding.toOpenPartialHomeomorph` simp lemmas do not
  fire there either: target `Set.image_univ.trans Subtype.range_val`, source `fun _ _ => trivial`, `eT.right_inv h`.
  Leftover `1 * g`/`1⁻¹`: `(congrArg (· * x) inv_one).trans ((one_mul _).trans h)`.  `congrArg (fun f ↦ f x) h` +
  `dsimp only at h` no progress: `DFunLike.congr_fun h x` with the target type stated.  After
  `refine Eq.trans ?_ (lemma …).symm` with a wrong-subtype coercion: `change (x).1 = (y).1.map …` first.
* `rw [fromBlocks_multiply]`/`submatrix_mul_equiv` with a block `fun _ _ => a`: `change` the goal to `Matrix.of …` first.
  `ContinuousAt.smul` is `@[to_fun]`: `.fun_smul`.  `rw [Measure.map_smul _ e.measurable.aemeasurable]`; behind a def
  also `(f := theDef)`.  `Finset.mem_map` via `primesEquiv.symm.toEmbedding`: `(Finset.mem_map_equiv (f :=
  primesEquiv.symm)).trans …`.  simp no longer reduces `(e.symm ≪≫ₗ (r ≪≫ₗ e)).toFun z`: `change`, then
  `e.symm_apply_apply`.

* Two spellings of one carrier: a lemma takes `[Group G]` from one spelling (subgroup on the abbrev/def alias) and
  `[MeasurableSpace G]` from the other (measure on the unfolded type); then `MeasurableInv`/`ContinuousInv`/`BorelSpace`
  is not found (v4.30 hid this with `respectTransparency false`): drop the option, apply the lemma with `@`, pass the
  alias's measurable-space instance and the instance terms explicitly.  `change ⇑h z` to `z ^ 2` for
  `def h := powMonoidHom 2` times out at whnf: `rw [h, powMonoidHom_apply]`.  `measurable_pi_lambda _ h` (deprecated alias
  of `Measurable.of_eval`, `f` now implicit): `Measurable.of_eval h` (replaced in advance library-wide 2026-12-28).  `apply IsOpen.inter` on `def S := {a | P a ∧ Q a}`:
  `have h := IsOpen.inter h₁ h₂; exact h`.  `rw [lemma]` whose left side is the value of a `let` in the goal no longer
  matches: pass the equation as a term (`congrArg f (lemma …).symm`).  `rw [Finset.prod_map]`: `refine
  (Finset.prod_map _ _ _).trans ?_`.

* `apply IsOpen.inter` no longer unifies `?s ∩ ?t` with `{x | A x ∧ B x}`: `simp only [Set.setOf_and]` first.  Induction
  steps that hold by `rfl` but whose `rw` fails on `ℚ_[(primesEquiv v).1]` terms: `(congrArg (eval _ ws) hstep).trans
  (ih _)`.  A `where`-defined homeomorphism that simp cannot unfold: private `…_apply … := rfl` lemma in the simp set.

* `Finsupp.mapDomain_apply hf` (injective version) is now `Finsupp.mapDomain_apply_of_injective hf`; the name
  `mapDomain_apply` now denotes a general lemma with `f` explicit (so name scans do not see this rename).

* `rw [Measure.map_smul _ hf]` with an unapplied map that `hf` describes differently (`(continuous_id.pow 2)…` is about
  `fun x => id x ^ 2`): name it, `Measure.map_smul _ (f := fun v => v ^ 2) hf`; subgroup inclusion `(f := H.subtype)
  continuous_subtype_val.measurable.aemeasurable`.  "failed to synthesize TopologicalSpace ↥(subgroup …)" in
  `continuous_subtype_val.comp (continuous_apply w)`: `(continuous_apply w).subtype_val`.  `infinitePi_map_piCongrLeft`
  against a `Measure.pi` def: `exact h.trans (Measure.infinitePi_eq_pi _)`.  A place `primesEquiv.symm ⟨2, Nat.prime_two⟩`
  (anonymous constructor is `{p // p.Prime}`, not `Nat.Primes`): helper `(primesEquiv x).1 = 2 := congrArg Subtype.val
  (primesEquiv.apply_symm_apply ⟨2, Nat.prime_two⟩)`.  `rw` missing a `⟨↑a, h⟩` that `Subtype.coe_eta` no longer
  collapses (predicates equal only by definition): `erw`.  simp leaves `({ toFun := split, … } z).1 ⟨v, _⟩ =
  z ⟨v, _⟩`: append `rfl`.

* `rw [← mul_assoc]` "did not find ?a * (?b * ?c)" on a quotient-group abbrev: `mul_assoc (G := T)`.  simp no longer
  reduces `Prod.map f g p` for a variable `p` (core `Prod.map_apply` needs a written pair): add `Prod.map_apply'`.
  `simp [QuotientGroup.mk']` unfolds to `MonoidHom.mk' QuotientGroup.mk _` and blocks `g • ↑x = ↑(g * x)`: leave it out.
  `e_apply` for `def e : Q₁.IsometryEquiv Q₂ where …` does not fire inside `simpa … using e.map_app _`, `rw` does:
  `have h := …; rw [e_apply] at h; simpa … using h`.  The `AEMeasurable` side goals of `rw [Measure.map_smul, …]` come
  last: add bullets at the end; in `all_goals first | …` put the `.aemeasurable` alternative before `simp only` ones.
  `padicValRat.pow` leaves no side goal; `padicValNat.self` → `Nat.multiplicity_self`, `padicValNat_primes` →
  `multiplicity_primes`.  A "(kernel) deterministic timeout" in an importer log can be transient: recompile first.

* Instance whose Prop arguments match only after unfolding a def (tail kernel `κ E h₁ h₂`, `E` a def): instance search
  no longer finds it: `haveI := theInstanceLemma … (explicit args)` before `infer_instance`.  `have h := congrArg (fun μ ↦
  μ s) heq; simp only at h` now fails ("no progress", `h` already beta-reduced): delete the `simp only at h`.
  `Finset.prod_le_one` (semiring version with nonnegativity) → `Finset.prod_le_one₀`.  `simpa [..] using
  measurable_iff_comap_le.mp hrep` (measurability of a quotient map through `comap`): `rw [MeasurableSpace.comap_comp];
  exact measurable_iff_comap_le.mp hrep` (applied in advance to the 3 other files with this pattern, 2026-12-28).

* `Measurable.find` infers `p` from `hp : ∀ n, MeasurableSet {x | p n x}`; with a set `def` the unifier unfolds it and
  gets another `p`/`Decidable` than the goal's `Nat.find`: pass `(p := fun n y => y ∈ S n)`.  `Continuous.mul` is
  `@[to_fun]`: `.fun_mul`.  After `IsQuotientMap.continuous_iff.mpr`/`apply Continuous.quotient_lift`, goals
  `Continuous (F ∘ Prod.map …)` once closed by `simpa [defs, Prod.map, …_mk] using h`: `exact h` (definitional through
  `Quot.lift`/`Quot.mk`).  Lemma for `E : _ ≃ₗ[A] _` applied to an `IsometryEquiv` (coercion `E.toLinearEquiv`): `exact`.

* `Measure.bind_smul` now takes `(c) (m) (hf : AEMeasurable f m)` too; for a kernel `κ`:
  `Measure.bind_smul _ _ κ.measurable.aemeasurable`.

* `Module.Basis.map_addHaar` dropped `[SecondCountableTopology F]`: explicit `@` applications need one `_` fewer.
  Instance search re-synthesizes instance arguments already assigned by unification: for an `addHaar` defined in another
  file with that file's `local instance` measurable/Borel space, `infer_instance` for `SFinite`/`SigmaFinite` fails;
  give the term with the defining file's instances named: `exact @instSFiniteOfSigmaFinite _ _ _
  (@Module.Basis.instSigmaFiniteAddHaar _ _ _ _ _ mE hE _)`.  `rw [myDef]` "Failed to rewrite using equation theorems"
  when `myDef` is applied to an argument whose type matches only after unfolding: `change` to the body, or
  `exact congrArg outerFn h`.  Kernel deterministic timeouts: test each part as its own lemma (scratch, low
  `maxHeartbeats`, temporary `debug.skipKernelTC`) to locate the slow check.

* `Measure.smul_apply` is a deprecated alias of the root `smul_apply` (class `IsSMulApply`); on measures over a
  "mixed" type the instance is not found: skip the rewrite, `(c • μ) s = ↑c * μ s` holds by definition (`exact`).
  `rw [Measure.map_apply hf hs] at h` on mixed types: `replace h := (Measure.map_apply hf hs).symm.trans h`.

* Local instances stated for `F.map (algebraMap ℚ K)` are not found for `V.specialOrthogonalMappedFormMatrix K` (instance
  search does not unfold that def): add a second local instance for that spelling (`Submodule.isTopologicalAddGroup _`).
  `simp_rw [lemma]` under a binder in a mixed goal: `have hfun : (fun i ↦ …) = fun i ↦ … := funext fun i ↦ lemma …`, then
  `(congrArg (fun f ↦ …) hfun).trans …`.  `simp only [e.symm_apply_apply] at h` with `e` on one spelling, its argument
  on the other: `(congrArg (fun y ↦ F (y, q.2)) (e.symm_apply_apply q.1)).symm.trans h`.  For `F : _ ≃ₜ* _`,
  `rw [Measure.map_smul _ F.measurable.aemeasurable]` "pattern not found" (`F.measurable` is about `⇑F.toHomeomorph`):
  `rw [Measure.map_smul]` then `exact F.measurable.aemeasurable`.  `convert … using 1` now stopping at `↔`: `hfun : f = g`,
  `rw [hfun]`, `exact h`.  Renames: `nnnorm_mul`/`nnnorm_ne_zero_iff`/`nnnorm_zero` → `nnNorm_*`,
  `Submodule.topologicalAddGroup` → `Submodule.isTopologicalAddGroup`; `dif_pos h` deprecated for `dite_eq_left h`.

* Kernel deterministic timeout from matching `⇑E.toHomeomorph` with `⇑E` for a concrete `≃ₜ*`: private
  `⇑F.toHomeomorph = ⇑F := rfl` for a variable `F`, then `rw` with it.  Kernel timeout from a `change` that unfolds
  `Quot.lift`/`Quot.map` maps, or Subgroup membership into an `OpenSubgroup` form: `change` only to the `…Map g` form and
  `rw` the `_mk` rfl lemmas, or use the `mem_…_iff` lemma.  Slow `erw [lintegral_map …]` on `{x // x ∈ {y | p y}}` vs
  `{y // p y}`: type the embedding `(Subtype.val : {v // p v} → α)`, `rw [lintegral_map (f := …)]`.  `Continuous.inv` is
  `@[to_fun]`: after `dsimp only` add `Pi.inv_apply`.  `Homeomorph.measurable` into a product of file-local Borel
  spaces (BorelSpace search times out): `letI` the factor BorelSpace and `SecondCountableTopology` instances.
  `ENNReal.le_tsum a` no longer infers the summand: `(f := …)`.

* `rw [← Quot.out_eq c]; apply QuotientGroup.eq.mpr; simp [s.2]` for `mk (Quot.out c * s) = c` fails (`G ⧸ S` vs
  `Quot ⇑(leftRel S)`): `rw [QuotientGroup.mk_mul_of_mem _ s.2]; exact Quot.out_eq c`.  `simp_rw [Measure.map_smul, …]`
  under `∑'` cannot supply `hf`: `rw [smul_eq_mul, ← ENNReal.tsum_mul_left]; refine tsum_congr fun i => ?_; exact
  congrArg (fun m : Measure _ => m s) (Measure.map_smul c hf)`.  `L.finiteAdelicFormMatrix` (over ℤ) vs
  `L.rationalQuadraticSpaceMatrix.finiteAdelicFormMatrix` (over ℚ) no longer bridged by simpa: `rw
  [RationalQuadraticSpaceMatrix.finiteAdelicFormMatrix, rationalQuadraticSpaceMatrix_pairingMatrix,
  ← L.finiteAdelicFormMatrix_eq_map_rationalFormMatrix]`, then `exact`.  For `e : G ≃ₜ* G`, `e.continuous` is about
  `⇑e.toHomeomorph`: `Measure.map_smul _ (f := e) e.continuous.aemeasurable`.  `dif_pos hv` not firing on a `dite`
  whose type has `Subtype.val (primesEquiv v)` (mixed term): use it as a term, `(dif_pos hv).symm`.

* `simpa [finiteAdelicQuadraticFormValue] using L.finiteAdelicBilinearFormValue_mem_integralFiniteAdeleSubring …` (ℤ vs ℚ
  form matrix): `have hmat : … = L.finiteAdelicFormMatrix := by rw [RationalQuadraticSpaceMatrix.finiteAdelicFormMatrix,
  rationalQuadraticSpaceMatrix_pairingMatrix, ← L.finiteAdelicFormMatrix_eq_map_rationalFormMatrix]`, then
  `rw [finiteAdelicQuadraticFormValue, hmat]; exact …`.  `Measurable.mul` is `@[to_fun]`: `measurable_const.mul h`
  gives `Measurable ((fun _ => c) * f)` and later `rw [lintegral_const_mul …]` patterns fail: `h.const_mul c`,
  `hf.fun_mul hg`.  `congr 1` whnf timeout on `χ a • Φ y = χ b • Φ y` (Circle smul): `refine congrArg (fun c : Circle =>
  c • Φ y) ?_`.

* A data `let f := fun v g ↦ (by simpa only [e, myEquiv] using (g : T (e v).1) : T v.1)` (term moved along a type
  equality that holds only by definition, e.g. `(e v).1 = v.1` for a `where`-built `Equiv`) fails "after
  simplification": give the `let` an explicit type and write the term directly (`let f : (v : J) → α (e v) → G v.1 :=
  fun _ g ↦ g.1`); later `rfl` steps work again.  "failed to synthesize TopologicalSpace/OpensMeasurableSpace
  {x // x ∈ …}" from `continuous_subtype_val.measurable.comp (measurable_pi_apply i)`: `(measurable_pi_apply i).subtype_val`.
  "unsolved goals case hf ⊢ AEMeasurable …" reported at a theorem's `:= by`: a bare `rw [Measure.map_smul]` inside.

* `rw [dif_pos h]`/`simp only [dif_pos h]` failing on a `dite` in a goal mixing `Nat.Primes` and `{p // p.Prime}`:
  `refine (dite_eq_left h).trans ?_` or `refine Eq.trans ?_ (dite_eq_left h).symm` (a bare `(dif_pos h).symm` calc step
  does not unify; `dif_pos`/`dif_neg` are deprecated for `dite_eq_left`/`dite_eq_right`, `Decidable` implicit).
  `κ ∘ₘ (c • μ)`: `Measure.comp_smul` (no measurability side goal) instead of `Measure.bind_smul`.
  `Measure.map_smul _ e.measurable.aemeasurable` for a homeomorphism of subgroup-subtype factors and their Pi products
  may need instances not found by search: `haveI` `TopologicalSpace.Subtype.secondCountableTopology _`,
  `TopologicalSpace.instSecondCountableTopologyForallOfCountable`, `Pi.borelSpace`.  `let k := Kernel.const _ μ` then
  `simpa only [Kernel.const_apply] using h` leaves `k ()`: put the `let` names into the simp set.

* `AEStronglyMeasurable.smul` is `@[to_fun]` (gives `f • g`): `.fun_smul` for `fun x ↦ f x • g x`.  `(hχ).comp (by
  fun_prop)` times out on `Fin n → RationalAdele`: give the continuity term (`continuous_neg.comp (continuous_id.mul
  continuous_const)`).  `Filter.Tendsto.div` (group with zero) yields `Tendsto (f / g)`, no `fun_div`: `have h :=
  hf.div hg h0; rw [zero_div] at h; exact h`.  For `F : _ ≃ₜ* _`: `(map_continuous F).measurable.aemeasurable` (about
  `⇑F` itself).  `RationalAdele` (`AdeleRing`) is a `def`: `Prod` simp lemmas (`Prod.snd_add`) no longer fire on
  `(u + algebraMap ℚ RationalAdele t).2`; the step is definitional (`exact h`).  `convert h using 1` between membership
  in a `Subring S` and in `S.toAddSubgroup`: rewrite the scalar to `1` instead, then `exact h`.

* Measure lemma stated with an `ℝ≥0` smul against a goal with `(↑c : ℝ≥0∞) •`: add `ENNReal.smul_def` to the `simpa`
  set (and the lemma's `def … : Prop` if its type is one).  `simp_rw [Measure.map_smul]` no progress on mixed goals:
  build the equation as a term, `(congrArg (Measure.map g) (Measure.map_smul c hf.aemeasurable)).trans
  (Measure.map_smul c hg.aemeasurable)` with `(Measure.map_map hg hf).trans …`.  whnf timeout in `exact hf.comp
  e.measurable` against a def when `f`/`e` is a `let`: write the lambda without `let`, prove `hfun : def = (fun z => …) ∘
  e := funext …`, `rw [hfun]; exact hf.comp e.measurable`.  `refine congrArg (_ * ·) ?_` "typeclass instance problem is
  stuck": give the types, `congrArg (fun t : ℝ => (_ : ℝ) * t)`, `congrArg (fun z : ℂ => ‖z‖)`.  Slow `erw
  [lintegral_map …]` on a value fiber: `have hemb : MeasurableEmbedding (Subtype.val : {v // form v = value} → space)`,
  `apply hemb.map_injective`, `rw [lintegral_map hweight hemb.measurable, …, lintegral_map (f := …) …]`.

* `simp only [dotProduct, Matrix.mulVec]` now unfolds the inner `∑` into `Quot.lift … Multiset.map`: for continuity use
  `continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)`.  Goal `f z.1` vs hypothesis
  `(Prod.map f g z).1`: add `Prod.map_fst, Prod.map_snd`.  `RationalQuadraticSpaceMatrix.realFormMatrix` is no longer
  unfolded by `simpa [Matrix.mul_apply]`: add it and `PositiveDefiniteIntegralLattice.rationalFormMatrix`.  `rw [lemma]` on
  an anonymous `ℤ_[p]` constructor `⟨v, hv1⟩`: `(lemma ⟨v, hv1⟩ k).mpr hv`.  whnf timeout at a theorem header from
  `congr 1` on `cexp a * cexp b = cexp c * cexp d`: `refine congrArg₂ (· * ·) (congrArg Complex.exp ?_) (congrArg
  Complex.exp ?_)` (the failed theorem then shows as "(kernel) unknown constant" later).
* `Summable.subtype`/`Multipliable.subtype` take a predicate `p : β → Prop`, not a set: `h.subtype Nat.Prime`;
  `(Real.summable_one_div_nat_pow (p := k)).mpr (by omega)`.  `ae_map_mem_range` is now `(hs : MeasurableSet (range f))
  (h : AEMeasurable f μ)` with `f`, `μ` implicit: `ae_map_mem_range hs hf.aemeasurable`.

* `subsetInclusionMap _ _ h : C(↥S, ↥T)` where the expected target is a subtype `{x // P x}` behind an abbrev: the unifier
  no longer solves `↥?T =?= {x // P x}`; pass `T := {x | P x}` explicitly (also in the `_val` lemma).  `rw
  [Matrix.toQuadraticForm', Matrix.toQuadraticMap', …]` "Failed to rewrite using equation theorems" when the goal shows
  the alias: order `Matrix.toQuadraticMap', Matrix.toQuadraticForm'`.  `convert hcoe using 1` now leaving two goals:
  `· rfl` / `· simp`.  `ext i j` on `ℤ_[p]` matrices then `apply Subtype.ext`: drop the `Subtype.ext` (ext reaches ℚ_[p]).

* `enorm` is renamed `eNorm`: `‖x‖ₑ` to `↑‖x‖₊` by `eNorm_eq_nnNorm` (`enorm_eq_nnnorm` deprecated).  `congr 1` now closes
  cast side goals itself: the old first bullet then hits the wrong goal ("instance problem is stuck", "rfl failed",
  "No goals"): delete it.  `dsimp only [Set.mem_setOf_eq] at h` "no progress" (dsimp cannot use the deprecated alias):
  `Set.mem_ofPred_eq`.  whnf timeout at a header from an argument `fun y ↦ lemma L a _` whose `_` must come from unifying
  values of two different subtype-valued defs: give the argument explicitly (8 s → 0.1 s).  `simp only [nsmul_eq_mul]`
  turns `N • u` on `Fin n → R` into `↑N * u` (Pi ring): `using!`.  `QuadraticMap.associated_apply` gives
  `⅟(2 : Module.End R N) • …` and simp makes `2⁻¹ (…)` that `ring` cannot close: first `Module.End.smul_def,
  QuadraticMap.half_moduleEnd_apply_eq_half_smul`.  Casts into `ZMod (primePowModulus 2 3)` vs `ZMod 8` (equal by
  definition): `by exact h` instead of `simpa [primePowModulus] using h`.  Checking a chain before its predecessor is
  built: concatenate the files into one scratch file (each in `section … end`, chain imports removed).

* `tsum_apply` for plain function types is now `Pi.tsum_apply` (root `tsum_apply` is the `FunLike` lemma).
  `mul_nonneg (mul_nonneg …)` against `a / b * c`: `/` is no longer unfolded: `div_nonneg`.  `by gcongr` timing out on
  `c * exp a * B ≤ c * exp b * B` with `set` variables: explicit `mul_le_mul_of_nonneg_right/left`.  An `if` under
  `open Classical` with condition on `![c, d] 0`: `simp only [Matrix.cons_val_zero, …]` rewrites the condition but keeps
  the old `Decidable` instance, later `rw`/`split_ifs` fail: `by_cases h`, `rw [ite_eq_left (show … from h)]` first.
  Mixed terms where `rw` fails and lemmas with `_` stay stuck (`↑⟨x, hx⟩ : ℝ≥0`, `Finset.prod_map` over
  `primesEquiv.toEmbedding`): use them as terms with every argument explicit, inside `Eq.trans`/`congrArg₂`.

* `congr 1` whnf timeout when a side goal compares real casts equal only after `push_cast` (congr tries `rfl` and
  unfolds the reals): `refine congrArg₂ (· * ·) ?_ ?_`, prove each side.  `rwa [Subgroup.coe_top, Set.preimage_univ] at
  h`: `rw [Subgroup.coe_top] at h; exact h` (`f ⁻¹' univ = univ` by definition).  `Nat.card_mono` on set-builder sets:
  give `(s := {z | …}) (t := {z | …})`.  Tool caveat: mtime-based freshness checks are wrong (sources newer than their
  valid oleans); check whether the `.olean` exists, or let `lake build` decide.

* `Int.cast : ℤ → ℤ` is no longer seen as `id`: `simpa only [Int.cast_id, Matrix.map_id] using h` leaves `M.map Int.cast`:
  `exact h` (definitional), or a helper `M.map (Int.cast : ℤ → ℤ) = M := by ext i j; simp` (common in Binary* files).
  `map_intCast` no longer rewrites `(Int.castRingHom R) b` for `b : ℤ`: `eq_intCast`.  `ω` vs `⟨0, 1⟩`: add
  `QuadraticAlgebra.omega`.  `x ∈ (↑I : Submodule R P)` vs `x ∈ I`: `FractionalIdeal.mem_coeToSubmodule`.  `F.toRingHom x`
  vs `F x` after `Ideal.map_span` (`RingEquiv.coe_toRingHom` does not fire): `simp only […] at hh; exact hh`.  `↑V v`
  vs `V v` for a `LinearEquiv`: `LinearEquiv.coe_coe`.  `fin_cases x <;> decide` on `ZMod 2`: `revert x; decide`.

* `padicValNat` is still its own def; bridge `Nat.padicValNat_def : padicValNat p n = multiplicity p n` (namespace `Nat`).
  The deprecated aliases (`padicValNat.eq_zero_of_not_dvd`, `.mul`, `.prime_pow`, `padicValNat_prime_prime_pow`) and
  `Nat.factorization_def` now state `multiplicity`: `rw [Nat.padicValNat_def]` first; new names
  `multiplicity_eq_zero_of_not_dvd`, `Nat.multiplicity_mul`, `multiplicity_prime_prime_pow`, `Nat.multiplicity_prime_pow`.
  `padicValInt p z` unfolds to `multiplicity p z.natAbs`.  `decide` "failed to synthesize Decidable (A = B)" when the
  types agree only after unfolding a def (`ZMod ↑(primePowModulus 5 2)` vs `ZMod 25`): decide the statement written over
  `ZMod 25`, then `exact`.  `(ZMod (normResidueModulus 2))ˣ` vs `(ZMod 8)ˣ` after `change`: prove a local `key : ∀ u :
  (ZMod 8)ˣ, …` and `exact key (normResidueUnits 2 u) h`.  `if` whose condition simp rewrote keeps the old `Decidable`
  instance: if definitional, `rfl`.  dite guard `↑a + 1 < 9` for `a : Fin 8` not discharged: helper with
  `dite_eq_left r.is_lt`.  Checking a whole unbuilt chain: `concat.py` + comment out `#assert_standard_axioms` +
  `lake env lean -DmaxErrors=100000` (54 modules ≈ 20 s).

* A set literal broken over lines at the top level inside the braces (`{f a⏎ (g x)}`) no longer parses ("unexpected
  token '}'; expected '|'", `∃ᵉ` errors): wrap the element in parentheses `{(f a⏎ (g x))}`.  `decide` on an equation
  whose sides' types agree only through a def: `ext i j; fin_cases i <;> fin_cases j <;> rfl`.  Simp lemma about
  `f (A : T)` (`T` a def for a subtype) stops firing once simp unfolded `let A := ⟨…⟩`: `simp only [C, lemma]` first.
  `simp only [if_pos rfl]` leaves `if True then …`: `ite_true`, or `(h).trans (ite_eq_left rfl)`.  FractionalIdeal vs
  Submodule membership: `rw [FractionalIdeal.mem_coe] at hh` before `convert`; in `simpa` add `FractionalIdeal.mem_coe`,
  `SetLike.mem_coe`.  `padicValNat_dvd_iff_le`/`pow_padicValNat_dvd` now give `multiplicity`: bridge with
  `Nat.padicValNat_def`.  `Units.coe_map` leaving `⇑(↑f : M →* N) x`: `MonoidHom.coe_ofClass` (`MonoidHom.coe_coe`
  deprecated); for an explicit `f.toMonoidHom` of a RingHom `using!`.  `algebraMap` from a local `φ.toAlgebra` vs `φ`:
  `RingHom.algebraMap_toAlgebra`.  `f.toLinearMap r`: `AlgHom.toLinearMap_apply`.  `Fintype.card ↑{x | p x}` vs
  `Fintype.card {x // p x}`: `Set.coe_ofPred` (`Set.coe_setOf` deprecated).  `simpa only [pow_one] using (inferInstance :
  Subsingleton (ZMod 2)ˣ)` for `(ZMod (2^1))ˣ`: `by exact (inferInstance : …)`.  `exact FractionalIdeal.mul_mem_mul hx hy`
  whnf timeout when the target ideal is a def: go through its membership lemma.

* `QuadraticAlgebra.re_*`/`im_*` lemmas are only `@[scoped simp]`: name them or `open scoped QuadraticAlgebra`.
  `NumberField.Units.torsionOrder` is `Nat.card (torsion K)`: drop `Nat.card_eq_fintype_card`.  `algebraMap (𝓞 K) K x`
  and `↑x` no longer match in simp: add an rfl helper in `algebraMap` form.  `Ideal.absNorm_eq_natCard` needs
  `[Infinite S]` (for `𝓞 K`: `import Mathlib.Algebra.CharZero.Infinite`); a missing instance shows as "stuck at solving
  universe constraint".  `rw [mul_comm] at h` rewriting inside an unfolded type (`QuadraticAlgebra R (-a*c) b`): build
  the equation as a term.  `padicValNat.pow` is now an alias of `Nat.multiplicity_pow (a n : ℕ)` (other arguments).
  Two `ZMod.castHom` maps from `ZMod (primePowModulus 2 2)` vs `ZMod 4` carry different `_proof_1` arguments: `exact`.

* `Ideal.absNorm I` is now `if I = ⊥ then 0 else cardQuot I`, no longer definitionally `Nat.card (S ⧸ I)`: bridge with
  `Ideal.absNorm_eq_natCard I` (needs `[Infinite S]`); for a subtype `Equiv.subtypeEquivRight fun J => by rw
  [Ideal.absNorm_eq_natCard]`.  `Ideal.absNorm_eq_zero_iff` needs `[Ring.HasFiniteQuotients S]`: `haveI :
  Ring.HasFiniteQuotients B := .of_module_finite ℤ B`.  `rationalPrimeValEmbedding` with `Function.Embedding.coeFn_mk`
  leaves `{ toFun := Subtype.val, … } x`: `rationalPrimeValEmbedding_apply`.  `padicValNat p g` inside a type (`z : ZMod
  (p^(k+padicValNat p g))`): `rw [Nat.padicValNat_def]` fails; `have := Nat.padicValNat_def (p := p) (n := g)` for omega.

* Clean-up phase: an alias rename must cover every in-file lemma whose statement mentions the alias (the alias is a
  separate constant: `rw`/`simp` with a renamed lemma fail on goals still showing the alias).  Fixing an error can reveal
  hidden warnings (unused section variables: `omit [...] in`).  `letI : T := v` → `let : T := v`: a following tactic
  line indented like the value (e.g. `    infer_instance`) is then parsed as an argument of `v`: dedent it.

* Clean-up fixes: `TensorProduct.induction_on` → `TensorProduct.inductionOn` (now the default eliminator): delete the
  `| zero =>` case, `tmul`/`add` unchanged.  Class-valued `def` used via
  `attribute [local instance]`/`letI` ("of class type is semireducible"): `@[instance_reducible]`.  Unused section
  hypothesis that other files pass by position: `omit h in` + the same binder as `(_h : …)`.  Unused-section-variable
  omits cascade: recompile and repeat.  `FractionalIdeal.spanSingleton` is a `→*₀`:
  `spanSingleton_mul_spanSingleton` → `← map_mul`, `spanSingleton_one` → `map_one` (plain `rw` works).
  `Measure.coe_smul` → `FunLike.coe_smul`.  `contrapose! h` "push Not made no progress": `contrapose h`.  Overlapping
  instances `[μ.IsAddHaarMeasure] [μ.IsAddLeftInvariant]`: drop the second.

* Heartbeat timeouts after removing `maxHeartbeats`: a goal can be small with sharing (~3k objects) but huge as a tree
  (~40M nodes; measurable-space instances over nested subgroup subtypes, `MeasurableSpace.pi`); every `rw` walks the
  tree (`kabstract` has no cache).  Cure: lemmas as terms (`Eq.trans`, `congrArg (fun m => …)`, `congrArg₂ Measure.prod`,
  `(Measure.map_map (by fun_prop) (by fun_prop)).symm.trans ?_`, calc steps `:= term`).  `CoeT` timeout when a bundled
  map (`≃ₜ`) stands where a function of an unfolded type is expected: write `⇑e`.  Slow `SFinite (Measure.infinitePi …)`
  search: local `have : SFinite … := @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)`.  Measuring:
  `#count_heartbeats in` (`import Mathlib.Util.CountHeartbeats`, scratch only).

* More clean-up fixes: "`all_goals` can be removed" may mean one goal is left: drop only `all_goals`.  Inside
  `namespace MeasureTheory.Measure` write `_root_.smul_apply`.  Prop-valued `@[implicit_reducible] noncomputable def` →
  `theorem`.  An instance no longer used by any theorem of a section: delete it from the `variable` line.  Omit warnings
  can appear only after an import is rebuilt (stale oleans hide them).  "simp already closes the goal" on `simpa [...]
  using h` → `simp [...]`.  Ambiguous `open Matrix` inside `namespace PositiveDefiniteIntegralLattice`: write the
  namespace it already resolves to (`_root_.PositiveDefiniteIntegralLattice.Matrix`).

* `ring` printing "Try this: ring_nf": write `ring_nf`.  `ENNReal.tsum_eq_zero` → `tsum_eq_zero_iff`, `ENNReal.tsum_le_tsum` →
  `tsum_le_tsum`.  `Measure.smul_apply`/`ContinuousLinearMap.smul_apply` → root `smul_apply` (fine under `open Matrix`,
  `Matrix.smul_apply` is protected).  `mul_le_one₀ ha hb₀ hb` → `(mul_le_of_le_one_left hb₀ ha).trans hb`.
  `RingOfIntegers.isPrincipalIdealRing_of_abs_discr_lt` → `NumberField.RingOfIntegers.…`.  Module
  `Mathlib.Topology.Separation.Profinite` → `Mathlib.Topology.Separation.Regular`.  Simp lemma with a lambda left side
  (".other key" warning): drop `@[simp]` (check importers with `attribute [-simp] Name`).  `lake env lean` "object file …
  does not exist" while another build runs: retry later.

* `CoeT (X ≃ₐ[R] Y) e (X' →ₐ[R] Y)` timeout where X and X' are two files' private abbrevs of one type: write
  `e.toAlgHom` (same term as the coercion).  `map_add` timeouts on maps between tensor-product abbrevs: local high-priority
  `AddHomClass (X →ₐ[ℚ] Y) X Y := inferInstance` (and for `≃ₐ`).  Leftover debug `trace "…"` tactics are unused-tactic
  warnings: delete them (and `import Mathlib.Tactic.Trace`).  `omit` fixes cascade across files: rebuild A before
  re-checking its importers.

* Generic `map_mul`/`map_add`/`map_inv` time out in `*HomClass` search on big carriers: protected `MonoidHom.map_mul`,
  `MulEquiv.map_mul`, `RingHom.map_add f.toRingHom` as terms.  `DivisionMonoid` search on a Pi of subgroups times out:
  `@… Group.toDivisionMonoid …`, or avoid inverses.  A `→*` def with tactic `toFun` and `change`-based fields times out:
  term `toFun`, fields `Subtype.ext (private helper)`.  `rw` with a measure lemma inside big product measures times out:
  calc steps as terms.  `#count_heartbeats in` runs with `maxHeartbeats 0`: test with the default limit first (one 6 GB
  runaway).

* Safe renames confirmed: `Submodule.closed_of_finiteDimensional` → `Submodule.isClosed_of_finiteDimensional`;
  `Measure.add_apply` → root `add_apply`; root `smul_apply` also inside `namespace QuadraticMap`; `ofReal_norm_eq_enorm` →
  `ofReal_norm`.  `simp … <;> rfl` with `rfl` "never executed": drop ` <;> rfl`; "`<;>` can be replaced with `;`": put
  `rfl` on its own line.

* `QuadraticMap.smul_apply` is a protected alias: root `smul_apply` works under `open QuadraticMap`.  `nnnorm` → `nnNorm` also
  in dot notation (`h.nnNorm` for `Measurable`) and `continuous_nnNorm`.  "`change …` does not change the goal": delete the
  whole (multi-line) change.

* An `omit [X] in` in an importer only compiles once the imported lemma no longer takes `[X]`: commit cross-file omit fixes
  together.  `Measure.coe_zero` → `FunLike.coe_zero`.

* Timeouts on huge goals (measured with the tactic form `#count_heartbeats`, scratch only): `set x := v with h` runs
  `rewrite … at *` (0.3–1 s each, even when nothing changes): use `set!` and rewrite only the hypotheses that need the
  name.  `obtain`/`rcases` on `∃` under a huge goal ~8k heartbeats each: `refine (h).elim fun x hx ↦ ?_`.  Every `rw`
  on the huge main goal ~2.3k: do the rewriting inside a `have` with a small statement and close the goal with one
  `exact` of `Eq.trans` terms.

* Long `rw` chain on a big measure goal: private helper over abstract types (measurable spaces as `{_ : MeasurableSpace X}`,
  `SFinite` facts as explicit `(h : SFinite μ)`), proved by `rw`, applied once as a term.  Heartbeats add up per
  declaration (async tactic blocks included): the reported position is only where the budget ran out; find the margin
  with a scratch copy at a lower file-wide `maxHeartbeats` (40k/80k), hotspots with `set_option profiler true in` +
  `profiler.threshold 50`.  `inferInstance : SFinite μ` can time out even with `SigmaFinite μ`: pass
  `@MeasureTheory.instSFiniteOfSigmaFinite _ _ _ h`; `SFinite (μ.map f)`: `Measure.instSFiniteMap`.  `Measure.map_prod_map`
  needs only `[SFinite μc]` (right factor).  Writing out every argument of `Measure.restrict_smul c ν (⇑e '' s)` can be
  slow: let unification fill coercion-bearing arguments.

* Slow concrete proof: move its algebra/measure core into private lemmas over abstract types (`{G K H : Type*} [Group G]
  …`, homs as arguments, measurable spaces implicit `{mH : MeasurableSpace H}`, `SFinite ν` explicit); the theorem
  becomes one term (340k → ~3k heartbeats).  Prove place-wise facts once for `(p : ℕ) [Fact p.Prime]` instead of
  `(Rat.HeightOneSpectrum.primesEquiv v.1).1`.  A `rw` that needs `backward.isDefEq.respectTransparency false`
  (`Nat.Primes` vs subtype): `exact` of the `_iff` lemma lets the option go.  `ring_nf <;> rfl` unused: `ring_nf`.

* A `rw` whose lemma arguments are metavariables, on a goal with several `⇑e (…)` coercions, tries an expensive failing
  unification at each: `refine Eq.trans ?_ (lemma with explicit args).symm` / `refine (e.apply_symm_apply _).trans ?_`.
  Kernel/measure lemmas as terms: `Kernel.parallelComp_apply κ η x`, `Measure.map_prod_map`, `(Measure.map_comp μ κ
  hf).symm`, `Measure.deterministic_comp_eq_map hf`, `Measure.comp_assoc`, `Kernel.comp_deterministic_eq_comap _ _`,
  `Measure.prod_comp_right`, `(Measure.compProd_eq_comp_prod _ _).symm.trans Measure.compProd_const`.
  `congrArg (fun k => k ∘ₘ μ) h`: type the binder `fun k : ProbabilityTheory.Kernel _ _ => …`.  Statements starting with
  `let`s: `intro V E B; exact <term>` instead of `dsimp only; rw …`.  `lake env lean --json` gives positions of the
  tactic-form `#count_heartbeats` output.

* `Measure.pi_map_pi` on a `MeasurableEquiv.piCongrRight` of big fibers times out: private helper over `{ι} [Fintype ι]
  {X Y : ι → Type*}` with `f : ∀ i, X i ≃ᵐ Y i` and per-factor `map (f i) (μ i) = q i • ν i`.  `SFinite` of big
  infinite-product/probability measures: abstract helpers `(h : IsProbabilityMeasure μ) : SFinite μ` and `(h : ∀ i,
  IsProbabilityMeasure (μ i)) : SFinite (Measure.infinitePi μ)` (by `inferInstance`).  Kernel-bind/`lintegral_prod` chains
  `(κ₁ ∥ₖ (κ₂ ∥ₖ κ₃)) ∘ₘ (μ₁.prod (μ₂.prod μ₃))`: abstract helper with explicit `IsSFiniteKernel`/`SFinite` hypotheses.

* `Mathlib.Topology.Separation.Lemmas` is an empty deprecated module: import `Mathlib.Topology.Separation.CompletelyRegular`.
  To test dropping `@[simp]` before rebuilding: scratch copies of importers with `attribute [-simp] Name` after the imports.

* `h ▸ e` inside `rw [...]` fails ("Invalid rewrite argument"): bind it with `have` first.  Final algebra on a big goal:
  `Eq.trans` with `congrArg (fun t : ℝ≥0∞ ↦ _ * (_ * t)) h` and a `(fun x y z w ↦ by ring : ∀ x y z w : ℝ≥0∞, …) _ _ _ _`
  lemma.  Unused `let`s in a statement: prefix with `_`.  After the alias rename, `rw [Matrix.toQuadraticMap',
  Matrix.toQuadraticForm', …]` fails: drop the first entry.  Instance lookup for `γ • x` on big subtypes (~0.2 s each)
  loses its cache whenever a local instance is added: pass such facts as terms.  The tactic form of `#count_heartbeats`
  can misplace costs; trust the command form + `trace.profiler`.

* Without `backward.isDefEq.respectTransparency false` (all removed 2026-12-28): `instTopologicalSpaceMatrix` is built with
  `inferInstanceAs`, so the `Matrix.Norms.Operator` norm topology and the matrix topology no longer unify: use the new
  scope `Matrix.Norms.OperatorMatrixTopology` (SMSFormula/MatrixOperatorNormMatrixTopology.lean: same L∞ operator norm
  with the matrix topology via `MetricSpace.replaceTopology`), or local instances for the other spelling.  `ℤ_[p]`:
  `isOpenEmbedding_coe` uses the subtype topology, `compactSpace` the metric one: continuity via `Metric.continuous_iff`.
  Sum of a normed-ring CLM and `ContinuousLinearMap.id` (two topologies) "failed to synthesize HAdd": `(id e : T)`.
  Private lemmas needing only a topology: drop `[NormedAddCommGroup X] [NormedSpace K X]`.  `ZMod (p^k)` vs
  `ZMod ↑(primePowModulus p k)`: helper over `ZMod a`.  `maxRecDepth` in `det_mul_det` with bases of `↥L` and
  `↥L.toSubmodule`: give all bases one spelling.

* Under `Matrix.Norms.Operator`, submodules of matrices get the subtype topology from instance search while
  `modelWithCornersSelf`/`ProperSpace`-derived instances use the norm topology: local `LocallyCompactSpace`/
  `SecondCountableTopology` via `@locallyCompact_of_proper _ _ (FiniteDimensional.proper_real _)`/`@secondCountable_of_proper
  …`; `BorelSpace`/`IsAddHaarMeasure`/charted-space `letI`s stated with an abbrev for the norm topology
  (`skewAdjointCoordinateNormTopology` in AdelicProperFinitePresentation); or the `Matrix.Norms.OperatorMatrixTopology`
  scope.  `@IsManifold.mk' 𝕜 _ _ _ _ _ _ I n M _ cs gr` for a non-instance charted space.  `mem_groupoid_of_pregroupoid.mpr
  ⟨?_, ?_⟩` + `simpa … using!` on mixed topologies.  `IsScalarTower ℚ A B` with a local `RingHom.toAlgebra`: SMuls as
  `Algebra.toSMul`, `IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)`.  `rw [continuous_pi_iff]` on `X → Matrix …`:
  `continuous_pi fun i => continuous_pi fun j => ?_`.  `fin_cases` on `ZMod 2` in `ext` goals: `obtain rfl | rfl : g = 0 ∨
  g = 1 := by revert g; decide`.  `calc` "Trans Eq Eq" with `Quot`-defs: chain `Quot.out_eq` terms with `.trans`.

* Measure on an unfolded carrier passed to a generic lemma for the alias (`V.RealSpecialOrthogonalGroup`, abbrev of the
  def `realSpecialOrthogonalMatrixSubgroup`): "BorelSpace/MeasurableSpace not found": `let μ : Measure Alias := μ'`
  (and `IsHaarMeasure μ`), pass `μ`; or `@lemma … aliasMeasurableSpace aliasBorelSpace …`.  `convert … using 1` leaving an
  HEq of CLM types: `h.congr_fderiv (ContinuousLinearMap.ext fun X => ?_)` + `change <pointwise value>`.
  `(f : Matrix …)` ascription on a Pi-valued term keeps Pi instances (`map_sum` fails): `Matrix.of`.
  `contMDiffAt_iff_of_mem_source … |>.2` with `(I := …) (I' := …) (n := …)` given.

* Big finite `decide` that needed `maxRecDepth`: `decide +kernel` (or `decide +revert +kernel`; a kernel proof, not
  `native_decide`).  `fin_cases r` on `r : ZMod n` gives `Fin n` literals (simp lemmas for `(k : ZMod n)` do not fire): a
  helper `∀ r : ZMod 8, r = 0 ∨ … ∨ r = 7` (`revert r; decide`) and `rcases … with rfl | …`.  "maximum recursion depth" in
  `exact`/`congr 1` with `let` names in the goal: `simp only [x, y]` first.  Type ascriptions do not change a term's
  spelling (`(X.1 : Matrix … (ZMod ↑m))` stays `ZMod 4`): pass the implicit argument (`Matrix.mulVec (α := …) X.1 v`).
  `simpa [primePowModulus, lemma]` between `ZMod ↑(primePowModulus p k)` and `ZMod 8`: `rw [lemma] at h; exact h`.
  `e.map_smul c x` hitting recursion depth on a Lie-subalgebra submodule: `simp only [A_apply, map_smul]`.

* "maximum recursion depth" when comparing two spellings of one concrete term (instance-only or proof-only differences,
  e.g. bases of `↥L` vs `↥L.toSubmodule`): at default transparency Lean unfolds `DFunLike.coe` and evaluates the bases;
  compare at reducible transparency (`with_reducible exact …`, `with_reducible rfl`) or make them opaque (`clear_value`).
  `rfl` between a definition body and a fresh copy can go deep because of auxiliary proofs (`X._proof_N`) vs raw proofs:
  `rw [defName]` or `unfold defName; with_reducible rfl`.  `(b.map f) i = f (b i)`: `Module.Basis.map_apply`, not `rfl`.
  A calc step that throws stops the other `by` blocks of the calc: expect more errors after the first fix.

* `simpa … using h` closes at reducible transparency: when only the subtype spelling differs (chart domain `↥(Opens …)`
  from `subtypeRestr` vs the subgroup carrier), use the defining lemma as a term (`(e.subtypeRestr_source hs).le h`) or
  `using!`.  Testing an importer while its import chain is broken: scratch file with buildable imports + the needed
  definitions pasted in + the importer's body.

* Real central-fiber chart (codomain `ℝˣ × V.RealSpecialOrthogonalGroup`): lemmas need `(H := ℝˣ × V.RealSpecialOrthogonalGroup)`;
  the scheme spelling makes `IsTopologicalGroup`/`MeasurableInv` unfindable.  Goals mixing spellings fail every
  `rw`/`simp`: chains of `refine (lemma).trans ?_`, `Eq.trans ?_ (lemma).symm`, `congrArg (fun s => …) h`; membership
  across spellings `(mem_iff _ _ x).trans (Iff.trans ?_ (mem_iff _ _ y).symm)`.  Haar uniqueness across spellings: an
  abstract private helper with explicit Haar hypotheses, called with measures retyped by `let μ : Measure (scheme) := …`.
  `map_prod_map` failing on `SFinite` for a mixed spelling: retype the measure and pass it explicitly.

* Recursion error on `change`/`exact` between `Basis.det` over `↥L` and bases over `↥L.toSubmodule`: unfold both sides to
  the same `reindex`/`map` form with `rw` (defs, `Basis.reindex_apply`, `Basis.map_apply`, `Equiv.symm_trans_apply`); the
  closing reducible `rfl` of `rw` accepts the two spellings.  Measure proofs mixing `specialFormPreservingMatrixSubgroup
  (W.pairingMatrix.map _)`, `W.specialOrthogonalMatrixGroup K`, `W.RealSpecialOrthogonalGroup` ("rw did not find
  pattern", "Trans Eq Eq", "failed to synthesize IsOpenPosMeasure"): give every `let` (measures, the `≃ₜ*`) the one
  spelling the sets and maps use; or a private helper over `{α} {_ : MeasurableSpace α}` (implicit, so unified).

* Explicit `(G := …)`/`(H := …)` must use the spelling of the arguments whose instances get unified: an explicit
  subgroup or hom argument brings its own `Group`/topology instances and decides the spelling even when `G`/`H` is
  written differently.  Retype the measure to the subgroup's spelling with a `let` (not `G`).  In an abstract helper
  whose carrier is spelled differently from the measure's type, give the carrier explicitly (`(β := Spelling)`);
  otherwise Lean looks for `MeasurableSpace` on the unfolded carrier (no instance outside its defining file).

* `SigmaFinite` of a measure built on the unfolded carrier but typed on an alias chart subtype: prove it once in a
  helper (retyped `ν`, `SigmaFinite.of_map`, the `map_…_subtype` lemma restated in the `ν` spelling).  For
  `SigmaFinite (haar.prod μ)` of a def typed with the alias: `have h : SigmaFinite (haar.prod ν) := inferInstance;
  exact h`.  `rw` whose metavariables meet mixed types (`Nat.Primes` vs subtype, `Fin n` vs `Fin U.rank`): pass the
  arguments explicitly; a leftover `a = a` differing in hidden instances closes by `rfl`.  `HasFDerivAt` domain or a
  `pi_map_pi` instance not matched: `(E := …)`, `(hμ := …)`.  A lemma taking `(h : mX = …)` given as `rfl` takes its
  instance from `rfl`'s type, so `rw` fails: use the lemma as a term (`.trans_ne`).  `simp` rewriting a subterm before
  a custom lemma fires: `simp [mine, -thatLemma]`.

* Two named measurable spaces equal only through a plain def (`MeasurableSpace.map V.fullAdelic…LeftQuotientMap (borel _)`
  vs `MeasurableSpace.map (leftCosetMap Γ) _`): `rw` cannot match them; `refine (lemma … rfl).trans ?_`.  Kernel lemmas
  (`Measure.prod_comp_right`) whose measure and kernel spell the carrier differently (a `let V` vs its value, local
  `DecidableEq` instances from two files): `IsSFiniteKernel (Kernel.id ∥ₖ κ)` not found; `have : IsMarkovKernel κ := …`
  and `@lemma … inst` with the instances explicit (`Kernel.instIsSFiniteKernelProdParallelComp`).

* Why the term fixes work: with the option at its default, `exact`/`refine` still compare implicit arguments at
  default transparency, but `rw`, `simp` and instance search compare them only at instance transparency (the old
  option bumped them to default).  So `infer_instance` failing or timing out on `SigmaFinite (μ.prod ν)`,
  `∀ i, SigmaFinite (μ i)` or `IsSFiniteKernel (id ∥ₖ κ)` (the file's measurable-space instance differs from the one
  in the measure's own type): give the instance as a term with the measures named,
  `Measure.prod.instSigmaFinite (μ := …) (ν := …)`, `‹SigmaFinite …›`.  A def mapping a measure on one spelling
  through a map on the other: in proofs `let μS : Measure (map's domain) := μ` and one `change`; later `rw`s then see
  one spelling.
* "failed to synthesize `Algebra ℚ ℚ_[p]`" (or similar) on one side of `=` whose argument's type spells the parameter
  through a def (`(e v).1` vs `v.1`): ascribe that side the other side's type `(… : T)`, so the instances come from the
  expected type in one spelling (the statement reads the same).
* `toOpenPartialHomeomorph`/`map_nhds_eq_of_equiv` need `CompleteSpace` for the norm uniformity: untyped
  `have := FiniteDimensional.proper 𝕜 T` (gives it through `complete_of_proper`).  `rw [← hf.map_nhds_eq_of_equiv]`
  against an instance-topology `𝓝`: `hf.map_nhds_eq_of_equiv.ge (image_mem_map h)`.  `rw [dite_eq_left h]` with the
  condition in the other spelling: `refine (dite_eq_left h).trans ?_`.  `ring` failing on identical-looking atoms (a
  preimage spelled two ways): `rw` with an `rfl` equation first, or `exact mul_right_comm _ _ _`.  `Measure.map id μ`
  not type-correct after `rw [hid]`: `(congrArg (Measure.map · μ) hid).trans Measure.map_id`.  A lemma with a
  scheme-typed `g` used at an alias `1`: `(lemma 1 y).symm.trans (one_smul _ y)`.
* `IsSFiniteKernel κ` (also for `Kernel.comap κ …`) for `let κ := L.…TailKernelAtSO …`: first
  `have : IsMarkovKernel κ := L.…KernelAtSO_isMarkov E hA hO`.  Files whose local measurable space on
  `HeightOnePadicSpecialOrthogonalGroup v` comes through the alias instance: "failed to synthesize SFinite μSO" in
  `lintegral_prod`; retype `μSO` with a typed `let`, give `IsProbabilityMeasure` as a term, close with the lemma as a
  term (not `simpa only [lets] using h`).  `isoEquiv ℚ (d⁻¹)` with `d : V.RationalSpecialOrthogonalGroup` takes the
  inverse in `V.specialOrthogonalMatrixGroup ℚ`: rewrite the other side, close with `congrArg … (helper V d⁻¹ x).symm`.

* `convert h using 1` leaving `Submodule.toAddSubgroup (comap …)` vs `AddSubgroup.comap f …` (or `Nat.card (M ⧸ p)` vs
  `p.toAddSubgroup.index`), where a bare `exact` times out at whnf: prove the subgroup equation by `rfl` in a `have`,
  `rw` it, then `exact`.  `simpa … using h` with `h : a ∣ b` against `∃ c, b = a * c`: `rw [...] at h; exact h`.
  `ext i j; simp` on `fromBlocks (fun _ _ => a) …` entries: write local blocks as `Matrix.of fun _ _ => a`.
* `e := Submodule.Quotient.equiv … (LinearEquiv.refl …) _` with the `@[simp]` lemma `e (D.mkQ x) = D'.mkQ x`: goals
  `e.symm … = e.symm (Submodule.Quotient.mk y)` need a private `e.symm (Submodule.Quotient.mk x) = Submodule.Quotient.mk x
  := (LinearEquiv.symm_apply_eq _).mpr (e_mkQ x).symm` in the simp set (or `using!`).  `simp [def,
  Submodule.Quotient.equiv]` now closes the `_mkQ` lemma itself: delete a trailing `rfl`.
* `Matrix.PosSemidef.dotProduct_mulVec_zero_iff` takes `x` implicitly: `(hA.dotProduct_mulVec_zero_iff (x := x)).mp`.
  `simp only [myDef, mk.injEq]` does nothing when a Prop field of `myDef … where` is an anonymous constructor for a
  def-Prop (`Even` as `⟨r, h⟩`): `exact (mk.injEq _ _ …).mpr h`.  `simpa using (Equiv.sum_comp e.toEquiv f).symm` for
  `e : _ ≃+ _` failing with identically printed types: `using!`.
* `change … at h` retypes `h` in place, also where `h` is an argument of a def in the goal, and a later `rw [thatDef]`
  fails ("Failed to rewrite using equation theorems"): `have h' : <unfolded> := h` instead.  An explicit
  `@TangentSpace … _ (modelWithCornersSelf K E) M _ cs x` on a matrix submodule has no tangent-space instances (subtype
  vs norm topology): `letI : ChartedSpace E M := cs; TangentSpace (modelWithCornersSelf K E) x` with the norm-topology
  bridge instance.  `HasMFDerivAt` unfolds to `tangentSpaceCastModel … ∘L f' ∘L ….symm`: `refine ⟨?_, ?_⟩`, apply
  `HasFDerivWithinAt.congr_of_eventuallyEq` first, then rewrite in the side goals.

Lean 4.36 is stricter than 4.30 (most new failures):

* `simp` does not unfold local `let` definitions inside proof terms, and it no longer matches simp lemmas whose
  left side is `f (mkQ x)` against `f ⟦x⟧` / `f (Submodule.Quotient.mk x)`, or `codRestrict`/`ofBijective` terms whose
  proofs mention `let` variables.  Fixes, in order of preference: the step holds by definition → `exact`/`change`;
  state the simp lemma in simp normal form (`Submodule.Quotient.mk x`, see `..._mk` next to `..._mkQ`); name the
  computation with `show … ; rw […]`; `simp +zetaDelta`.
* `rw` checks that the goal is type-correct at implicit transparency: terms that pass a `Matrix ι ι K` where
  `ι → ι → K` is expected (e.g. `Function.update (1 : Matrix ι ι K) i r`) are rejected; write them with `Matrix.of`.
* `convert … using n` leaves instance equalities (e.g. the matrix topology vs. the topology of the operator
  norm), true by definition: append `<;> try rfl`.  Across `Matrix ι ι K` / `ι → ι → K` it stops at `↔`; use
  `HasFDerivAt.congr_fderiv` or a continuous linear equivalence instead.
* Elaboration order: `fun _ hg ↦ hg.1` against a set not yet known fails; write `fun _ hg ↦ by exact hg.1`.
* `Set`-valued (and other) definitions using noncomputable definitions need `noncomputable`.
* `Submodule.ClosedComplemented.of_finiteDimensional` needs `PolynormableSpace`; for matrices:
  `haveI : PolynormableSpace K (Matrix ι ι K) := inferInstanceAs (PolynormableSpace K (ι → ι → K))`.

## State (2026-12-28) — port and clean-up done, no `set_option` at all

`lake build` (the whole library, 1866 modules incl. the new `SMSFormula.MatrixOperatorNormMatrixTopology`) and
`lake build Solution` succeed on Lean v4.36.0 / Mathlib v4.36.0 with **0 errors and 0 warnings**; the library has **no `set_option` line at
all**: besides the heartbeat, linter-off and diagnostics options of the first clean-up, the 256
inherited `set_option backward.isDefEq.respectTransparency false` and the 20 `set_option maxRecDepth` were removed
(from 145 files) and the 112 files that then failed repaired (fix patterns above, from "Without
`backward.isDefEq.respectTransparency false`").  The seven theorems of `comparator.json` use only
`[propext, Classical.choice, Quot.sound]`.

Imports: 952 library-internal import lines that the files did not need were removed and 76 direct ones added (74 of
library files, 2 of Mathlib files; 551 files; 4513 → 3637 import lines).  Found by reading the compiled files: every file keeps the library modules whose
constants it uses, the files that define syntax or global attributes, and the tactic modules (Mathlib.Tactic, Lean,
Batteries, Aesop, …) and Mathlib modules whose constants it uses; names used only in `variable` lines or in `example`s
and `#print` commands (MainResults.lean) were added back by hand.  The longest chain of library imports went from 327
to 302 files and a file loads on average 398 instead of 436 library files.  Two pairs of library files declare the
same theorem name (`realQuadraticPhase_mul_polarRealGaussian_real`, `integerVectorReal_zero`); Lean accepts loading
both, but a file declaring one must not import the other.  `lake build Challenge` gives only the 7 `sorry` warnings of the challenge
statements (by design).

Statement-level changes, all forced by Mathlib or by linters (no mathematical content changed): those of the port
(`Coarea.map_smul_eq_smul_of_map_eq` gained `[BorelSpace X]`; library `GeneralLinearGroup.reindex` replaced by
Mathlib's; some Prop `instance`s with uninferable hypotheses became `theorem`s; `rationalAdeleFourierCharAlgHom_apply`
uses `.coeff`); those of the clean-up (omitted unused instance arguments, Prop `def` → `theorem`,
`@[instance_reducible]` on class-valued defs, `_`-prefixed unused binders, two unused hypotheses dropped, redundant
`[IsAddLeftInvariant]` next to `[IsAddHaarMeasure]` removed, two `@[simp]` removed from lambda-headed lemmas,
`CartanMatrix.E₈` written `CartanMatrix.E 8`, also in Challenge.lean, same matrix; explicit `.toAlgHom` in two
statements; `QuadraticMap.polarMatrix_toQuadraticMap'` states its claim with `Matrix.toQuadraticForm'`, the new
name of the same map; in `AdelicProperFinitePresentationContDiff` (used by no other file) two Prop defs became theorems and five
tangent-space types are written `letI : ChartedSpace E M := cs; TangentSpace (modelWithCornersSelf K E) x`, same meaning); of the option removal: a type ascription on one right-hand side
(`blockFiniteExceptionalOverlapToExceptionalProduct_apply`, reads the same), two public helper theorems
(`real/padicCliffordSpinCandidateIdentityChartTargetMeasure_sigmaFinite`) and private helpers.

Check: `lake exe cache get`, `lake build Solution` (0 errors, 0 warnings), and `#print axioms` for the four theorems
of `Solution.lean`.
