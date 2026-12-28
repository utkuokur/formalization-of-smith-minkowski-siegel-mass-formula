import SMSFormula.RationalCliffordGeneralSpinHorizontalIntegralTwoSheetMass
import SMSFormula.RationalPadicIntegralUnitSquareIndex
import SMSFormula.QuadraticPadicCayleyStabilizerGlobal
import SMSFormula.RationalSpecialOrthogonalIntegralLocalFactorNormalization
import SMSFormula.RationalCliffordGeneralSpinPlacewiseHorizontalUnimodular
import SMSFormula.RationalCliffordGeneralSpinLatticeFiniteAdelicSOSurjectivity

/-! The GSpin central factor at an odd horizontal good place. For
the horizontal p-adic `GSpin` Haar, with integral lifts of integral `SO`
points (the integral Cartan–Dieudonné lift at odd unimodular places),

`v^G_{V,p} = Haar(ℤ_p^×) · vol_SO(SO_int)`,

where `Haar` is the multiplicative Haar of the product measure and `vol_SO`
the invariant differential `SO` measure, i.e. `v^G_{V,p}` is the
height-one integral `SO` volume times the common central mass `Haar(ℤ_p^×)`.
The two sheets (factor 2) and the index-two unit square class (factor 1/2)
cancel: over each integral `g` the slice of the central-fiber image is the
translate `ν(y)·(ℤ_p^× ∩ squares)` for an integral lift `y` of `g`. The common
factor `Haar(ℤ_p^×)` is independent of `V`, so it cancels in `v^G_V / v^G_W`.
No section, sheet or square-class representative enters the statement. -/
noncomputable section
open MeasureTheory Set PositiveDefiniteIntegralLattice
open scoped ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ} (V : RationalQuadraticSpaceMatrix n)

local instance centralFactorPrimeFact (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance centralFactorDecidableEq : DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _


noncomputable local instance centralFactorPadicUnitMeasurableSpace (p : ℕ) [Fact (Nat.Prime p)] :
    MeasurableSpace ℚ_[p]ˣ := borel _

noncomputable local instance centralFactorPadicUnitBorelSpace (p : ℕ) [Fact (Nat.Prime p)] :
    BorelSpace ℚ_[p]ˣ := ⟨rfl⟩

noncomputable local instance centralFactorPadicSOMeasurableSpace (p : ℕ) [Fact (Nat.Prime p)] :
    MeasurableSpace (V.specialOrthogonalMatrixGroup ℚ_[p]) :=
  V.padicSpecialOrthogonalGroupMeasurableSpace_spinorNorm p

noncomputable local instance centralFactorPadicSOBorelSpace (p : ℕ) [Fact (Nat.Prime p)] :
    BorelSpace (V.specialOrthogonalMatrixGroup ℚ_[p]) :=
  V.padicSpecialOrthogonalGroupBorelSpace_spinorNorm p

/-- The integral units meeting the squares form the square subgroup of the
integral units. -/
theorem padicIntegralUnits_inf_square_subgroupOf (p : ℕ) [Fact p.Prime] :
    (padicIntegralUnitsSubgroup p ⊓ Subgroup.square ℚ_[p]ˣ).subgroupOf (padicIntegralUnitsSubgroup p) =
      Subgroup.square (padicIntegralUnitsSubgroup p) := by
  ext u
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_inf, Subgroup.mem_square, Subgroup.mem_square]
  constructor
  · rintro ⟨-, z, hz⟩
    have hzmem : z ∈ padicIntegralUnitsSubgroup p :=
      Rat.mem_padicIntegralUnitsSubgroup_of_sq_mem p z (by rw [pow_two, ← hz]; exact u.2)
    exact ⟨⟨z, hzmem⟩, Subtype.ext hz⟩
  · rintro ⟨z, hz⟩
    exact ⟨u.2, z.1, congrArg Subtype.val hz⟩

/-- Half square class: at an odd prime the multiplicative Haar of
the integral units is twice that of the integral unit squares. -/
theorem haar_padicIntegralUnits_eq_two_mul (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (Measure.haar : Measure ℚ_[p]ˣ) (padicIntegralUnitsSubgroup p : Set ℚ_[p]ˣ) =
      2 * (Measure.haar : Measure ℚ_[p]ˣ)
        ((padicIntegralUnitsSubgroup p ⊓ Subgroup.square ℚ_[p]ˣ : Subgroup ℚ_[p]ˣ) : Set ℚ_[p]ˣ) := by
  have hrel : (padicIntegralUnitsSubgroup p ⊓ Subgroup.square ℚ_[p]ˣ).relIndex
      (padicIntegralUnitsSubgroup p) = 2 := by
    rw [Subgroup.relIndex, padicIntegralUnits_inf_square_subgroupOf,
      Rat.index_square_padicIntegralUnitsSubgroup_eq_two_of_ne_two p hp]
  have hmeas : MeasurableSet ((padicIntegralUnitsSubgroup p ⊓ Subgroup.square ℚ_[p]ˣ :
      Subgroup ℚ_[p]ˣ) : Set ℚ_[p]ˣ) :=
    ((isOpen_padicIntegralUnitsSubgroup p).inter (Rat.isOpen_square_padicUnitsSubgroup p)).measurableSet
  have h := MeasureTheory.measure_subgroup_eq_relIndex_mul (Measure.haar : Measure ℚ_[p]ˣ)
    (K := padicIntegralUnitsSubgroup p) inf_le_left (by rw [hrel]; norm_num) hmeas
  rw [hrel] at h
  exact_mod_cast h

/-- The common central mass `Haar(ℤ_p^×)` of the multiplicative Haar. -/
def padicIntegralUnitsHaarMass (p : ℕ) [Fact p.Prime] : ℝ≥0∞ :=
  (Measure.haar : Measure ℚ_[p]ˣ) (padicIntegralUnitsSubgroup p : Set ℚ_[p]ˣ)

/-- Slices of the integral part of a central-fiber image, in an abstract group setting: over a
point `g ∈ T` with a lift `y`, the slice is the translate `fν(y) · (U ∩ squares)`. -/
private theorem preimage_prodMk_inter_range_eq {G K H : Type*} [Group G] [CommGroup K] [Group H]
    (fν : G →* K) (fπ : G →* H) (s : K →* G) (hs : ∀ a, fν (s a) = a ^ 2)
    (hker : s.range = fπ.ker) (U : Subgroup K) (T : Subgroup H) {g : H} (hg : g ∈ T) {y : G}
    (hyU : fν y ∈ U) (hyg : fπ y = g) :
    (fun t ↦ (t, g)) ⁻¹' (((U : Set K) ×ˢ (T : Set H)) ∩ Set.range (fν.prod fπ)) =
      (fun t ↦ (fν y)⁻¹ * t) ⁻¹' ((U ⊓ Subgroup.square K : Subgroup K) : Set K) := by
  ext t
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, SetLike.mem_coe, Set.mem_range,
    Subgroup.mem_inf, Subgroup.mem_square, MonoidHom.prod_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ht, -⟩, x, hxν, hxπ⟩
    have hk : x * y⁻¹ ∈ s.range := by
      rw [hker, MonoidHom.mem_ker, map_mul, map_inv, hxπ, hyg, mul_inv_cancel]
    obtain ⟨a, ha⟩ := hk
    refine ⟨U.mul_mem (U.inv_mem hyU) ht, a, ?_⟩
    rw [← hxν, ← inv_mul_cancel_right x y, ← ha, map_mul, hs, pow_two, mul_comm (a * a),
      inv_mul_cancel_left]
  · rintro ⟨hmem, b, hb⟩
    have hsb : fπ (s b) = 1 := by
      rw [← MonoidHom.mem_ker, ← hker]
      exact ⟨b, rfl⟩
    refine ⟨⟨?_, hg⟩, s b * y, ?_, ?_⟩
    · simpa using U.mul_mem hyU hmem
    · rw [map_mul, hs, pow_two, ← hb, mul_comm, mul_inv_cancel_left]
    · rw [map_mul, hsb, one_mul, hyg]

/-- The product measure of the integral part of a central-fiber image, in an abstract
group setting: `(μ × ν)((U × T) ∩ range (fν, fπ)) = μ(U ∩ squares) · ν(T)`. -/
private theorem prod_inter_range_eq_mul {G K H : Type*} [Group G] [CommGroup K] [Group H]
    {mK : MeasurableSpace K} {mH : MeasurableSpace H} (μ : Measure K) (ν : Measure H) [SFinite μ]
    (hν : SFinite ν) (hμ : ∀ (c : K) (B : Set K), μ ((fun t ↦ c * t) ⁻¹' B) = μ B)
    (fν : G →* K) (fπ : G →* H) (s : K →* G) (hs : ∀ a, fν (s a) = a ^ 2)
    (hker : s.range = fπ.ker) (U : Subgroup K) (T : Subgroup H) (hT : MeasurableSet (T : Set H))
    (hA : MeasurableSet (((U : Set K) ×ˢ (T : Set H)) ∩ Set.range (fν.prod fπ)))
    (hlift : ∀ g ∈ T, ∃ y, fν y ∈ U ∧ fπ y = g) :
    (μ.prod ν) (((U : Set K) ×ˢ (T : Set H)) ∩ Set.range (fν.prod fπ)) =
      μ ((U ⊓ Subgroup.square K : Subgroup K) : Set K) * ν T := by
  have hslice : ∀ g, μ ((fun t ↦ (t, g)) ⁻¹' (((U : Set K) ×ˢ (T : Set H)) ∩
      Set.range (fν.prod fπ))) =
        (T : Set H).indicator (fun _ ↦ μ ((U ⊓ Subgroup.square K : Subgroup K) : Set K)) g := by
    intro g
    by_cases hg : g ∈ T
    · obtain ⟨y, hyU, hyg⟩ := hlift g hg
      rw [Set.indicator_of_mem hg, preimage_prodMk_inter_range_eq fν fπ s hs hker U T hg hyU hyg,
        hμ]
    · rw [Set.indicator_of_notMem hg]
      exact measure_mono_null (fun t ht ↦ (hg ht.1.2).elim) measure_empty
  rw [Measure.prod_apply_symm hA, lintegral_congr hslice, lintegral_indicator_const hT]

/-- The central factor of the product measure at an odd prime, given integral lifts:
`2 · (Haar × vol_SO)((ℤ_p^× × SO_int) ∩ range φ) = Haar(ℤ_p^×) · vol_SO(SO_int)`. -/
private theorem two_mul_differentialProductMeasure_eq_haar_mul (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hlift : ∀ g ∈ V.padicSpecialOrthogonalIntegralSubgroup p,
      ∃ y : V.CliffordGeneralSpinIntrinsicPoint ℚ_[p],
        CliffordGeneralSpinIntrinsicPoint.similitudeGroupHom V ℚ_[p] y ∈
            padicIntegralUnitsSubgroup p ∧
          CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom V ℚ_[p] y = g) :
    2 * V.padicCliffordGeneralSpinHorizontalDifferentialProductMeasure p
        (((padicIntegralUnitsSubgroup p : Set ℚ_[p]ˣ) ×ˢ
            (V.padicSpecialOrthogonalIntegralSubgroup p :
              Set (V.specialOrthogonalMatrixGroup ℚ_[p]))) ∩
          Set.range (CliffordGeneralSpinIntrinsicPoint.centralFiberGroupHom V ℚ_[p])) =
      padicIntegralUnitsHaarMass p *
        V.padicInvariantDifferentialGroupMeasure p
          (V.padicSpecialOrthogonalIntegralSubgroup p :
            Set (V.specialOrthogonalMatrixGroup ℚ_[p])) := by
  have hsf := @instSFiniteOfSigmaFinite _ _ _
    (padicCayleySpecialOrthogonalDifferentialMeasure_sigmaFinite p n V.pairingMatrix V.form_symm
      V.form_det_ne_zero)
  have hGo := V.isOpen_padicSpecialOrthogonalIntegralSubgroup p
  have hA : MeasurableSet
      (((padicIntegralUnitsSubgroup p : Set ℚ_[p]ˣ) ×ˢ
          (V.padicSpecialOrthogonalIntegralSubgroup p :
            Set (V.specialOrthogonalMatrixGroup ℚ_[p]))) ∩
        Set.range (CliffordGeneralSpinIntrinsicPoint.centralFiberGroupHom V ℚ_[p])) :=
    (((isOpen_padicIntegralUnitsSubgroup p).prod hGo).inter
      (V.isOpen_padicCliffordGeneralSpinCentralFiberImage p)).measurableSet
  exact (congrArg (2 * ·) (prod_inter_range_eq_mul (Measure.haar : Measure ℚ_[p]ˣ)
      (V.padicInvariantDifferentialGroupMeasure p) hsf (measure_preimage_mul _)
      (CliffordGeneralSpinIntrinsicPoint.similitudeGroupHom V ℚ_[p])
      (CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom V ℚ_[p])
      (CliffordGeneralSpinIntrinsicPoint.scalarGroupHom V ℚ_[p])
      (CliffordGeneralSpinIntrinsicPoint.similitudeGroupHom_comp_scalarGroupHom V ℚ_[p])
      (CliffordGeneralSpinIntrinsicPoint.range_scalarGroupHom_eq_ker_toSpecialOrthogonalGroupHom V
        ℚ_[p])
      (padicIntegralUnitsSubgroup p) (V.padicSpecialOrthogonalIntegralSubgroup p)
      hGo.measurableSet hA hlift)).trans
    ((mul_assoc _ _ _).symm.trans (congrArg (· * _) (haar_padicIntegralUnits_eq_two_mul p hp).symm))

/-- Central factor: at an odd horizontal good place with integral lifts,
`v^G_{V,p} = Haar(ℤ_p^×) · vol_SO(SO_int)`. -/
theorem padicCliffordGeneralSpinHorizontalIntegralVolume_eq_haar_mul
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : V.CliffordGeneralSpinHorizontalIntegralPlace S)
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v.1).1 ≠ 2)
    (hlift : ∀ g : V.specialOrthogonalMatrixGroup ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1],
      g ∈ V.padicSpecialOrthogonalIntegralSubgroup (Rat.HeightOneSpectrum.primesEquiv v.1).1 →
      ∃ y : V.CliffordGeneralSpinIntrinsicPoint ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1],
        V.PadicCliffordGeneralSpinIsIntegral (Rat.HeightOneSpectrum.primesEquiv v.1).1 y ∧
          CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom V _ y = g) :
    V.padicCliffordGeneralSpinHorizontalIntegralVolume v.1 =
      padicIntegralUnitsHaarMass (Rat.HeightOneSpectrum.primesEquiv v.1).1 *
        V.padicInvariantDifferentialGroupMeasure (Rat.HeightOneSpectrum.primesEquiv v.1).1
          (V.padicSpecialOrthogonalIntegralSubgroup (Rat.HeightOneSpectrum.primesEquiv v.1).1 :
            Set (V.specialOrthogonalMatrixGroup ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1])) :=
  (V.padicCliffordGeneralSpinHorizontalIntegralVolume_eq_two_mul S v hlift).trans
    (V.two_mul_differentialProductMeasure_eq_haar_mul _ hp2
      fun g hg ↦ (hlift g hg).imp fun _ hy ↦ ⟨hy.1.2.2.1, hy.2⟩)

/-- The integral `SO` subgroup at `p` is the height-one integral local
factor. -/
theorem padicSpecialOrthogonalIntegralSubgroup_eq_heightOne (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    (V.padicSpecialOrthogonalIntegralSubgroup (Rat.HeightOneSpectrum.primesEquiv v).1 :
      Set (V.specialOrthogonalMatrixGroup ℚ_[(Rat.HeightOneSpectrum.primesEquiv v).1])) =
      (V.heightOnePadicSpecialOrthogonalIntegralSubgroup v : Set (V.HeightOnePadicSpecialOrthogonalGroup v)) := by
  ext g
  exact (V.mem_heightOnePadicSpecialOrthogonalIntegralSubgroup_iff_padic v g).symm

/-- Central factor in the height-one volumes, for integral lattices at odd
unimodular admissible horizontal good places:
`v^G_{V,p} = Haar(ℤ_p^×) · heightOnePadicSpecialOrthogonalIntegralVolume V v`. -/
theorem padicCliffordGeneralSpinHorizontalIntegralVolume_eq_haar_mul_heightOne {r : ℕ}
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : L.rationalQuadraticSpaceMatrix.CliffordGeneralSpinHorizontalIntegralPlace S)
    (hvAdmissible : v.1 ∉
      L.rationalQuadraticSpaceMatrix.cliffordSpinCandidateAdmissibleExceptionalPlaces ∅)
    (hvOdd : v.1 ∉
      L.rationalQuadraticSpaceMatrix.cliffordSpinCandidateOddUnimodularBadPlaces)
    (hp2 : (Rat.HeightOneSpectrum.primesEquiv v.1).1 ≠ 2) :
    L.rationalQuadraticSpaceMatrix.padicCliffordGeneralSpinHorizontalIntegralVolume v.1 =
      padicIntegralUnitsHaarMass (Rat.HeightOneSpectrum.primesEquiv v.1).1 *
        L.rationalQuadraticSpaceMatrix.heightOnePadicSpecialOrthogonalIntegralVolume v.1 := by
  have hlift : ∀ g : L.rationalQuadraticSpaceMatrix.specialOrthogonalMatrixGroup
        ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1],
      g ∈ L.rationalQuadraticSpaceMatrix.padicSpecialOrthogonalIntegralSubgroup
        (Rat.HeightOneSpectrum.primesEquiv v.1).1 →
      ∃ y : L.rationalQuadraticSpaceMatrix.CliffordGeneralSpinIntrinsicPoint
          ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1],
        L.rationalQuadraticSpaceMatrix.PadicCliffordGeneralSpinIsIntegral
          (Rat.HeightOneSpectrum.primesEquiv v.1).1 y ∧
          CliffordGeneralSpinIntrinsicPoint.toSpecialOrthogonalGroupHom
            L.rationalQuadraticSpaceMatrix _ y = g := by
    intro g hg
    have hg' : g ∈ L.rationalQuadraticSpaceMatrix.heightOnePadicSpecialOrthogonalIntegralSubgroup v.1 := by
      have := congrArg (fun T ↦ g ∈ T)
        (L.rationalQuadraticSpaceMatrix.padicSpecialOrthogonalIntegralSubgroup_eq_heightOne v.1)
      exact this.mp hg
    obtain ⟨x, hx, hxg⟩ := L.exists_integral_padicCliffordGeneralSpin_toSpecialOrthogonal_eq
      ⟨v.1, hvAdmissible⟩ hvOdd
      (L.rationalQuadraticSpaceMatrix.cliffordGeneralSpinIntegralStructureAt_of_not_mem_horizontalBadPlaces
        v.1 (fun hv ↦ v.2 (Finset.mem_union_right S hv))) ⟨g, hg'⟩
    exact ⟨x, hx, hxg⟩
  rw [L.rationalQuadraticSpaceMatrix.padicCliffordGeneralSpinHorizontalIntegralVolume_eq_haar_mul S v hp2
    hlift, heightOnePadicSpecialOrthogonalIntegralVolume,
    L.rationalQuadraticSpaceMatrix.padicSpecialOrthogonalIntegralSubgroup_eq_heightOne v.1]

end RationalQuadraticSpaceMatrix
