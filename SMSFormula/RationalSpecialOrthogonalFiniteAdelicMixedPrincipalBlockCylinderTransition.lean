import SMSFormula.RationalSpecialOrthogonalFiniteAdelicMixedPrincipalBlockProductComap
import SMSFormula.InfinitePiSubtypeProdPartition

/-!
# Measure transitions for mixed finite-adelic principal-block cylinders

For finite exceptional sets `S ⊆ T`, this module conjugates the direct
source-coordinate transition comparison through the exact exceptional and
integral-tail splittings.  The finite exceptional product and normalized
infinite tail split as the literal old/new product measures.  Consequently,
comapping the `T` mixed-block cylinder along the direct block embedding gives
the literal transition volume times the `S` mixed-block cylinder.

The infinite-tail proof is a direct product-measure argument.  The reusable
partition theorem for `Measure.infinitePi`
(`SMSFormula.InfinitePiSubtypeProdPartition`) is combined with explicit
reindexing equivalences.  No
topology or measure is transported through the restricted-family block
equivalence, and no global finite-adelic measure is constructed.
-/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ}


local instance mixedPrincipalBlockCylinderTransitionDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance mixedPrincipalBlockCylinderTransitionPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance mixedPrincipalBlockCylinderTransitionGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace (V.HeightOnePadicSpecialOrthogonalGroup v) :=
  borel _

local instance mixedPrincipalBlockCylinderTransitionGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace (V.HeightOnePadicSpecialOrthogonalGroup v) :=
  ⟨rfl⟩

local instance mixedPrincipalBlockCylinderTransitionGroupSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.HeightOnePadicSpecialOrthogonalGroup v) :=
  PositiveDefiniteIntegralLattice.padicCayleySpecialOrthogonalGroup_secondCountable
    V.pairingMatrix (Rat.HeightOneSpectrum.primesEquiv v).1

local instance mixedPrincipalBlockCylinderTransitionIntegralSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.HeightOnePadicSpecialOrthogonalIntegralGroup v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance mixedPrincipalBlockCylinderTransitionIntegralBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace (V.HeightOnePadicSpecialOrthogonalIntegralGroup v) :=
  Subtype.borelSpace _

local instance mixedPrincipalBlockCylinderTransitionLocalFactorSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalPrincipalBlockLocalFactor S v) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance mixedPrincipalBlockCylinderTransitionLocalFactorBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalPrincipalBlockLocalFactor S v) :=
  Subtype.borelSpace _

local instance mixedPrincipalBlockCylinderTransitionExceptionalSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance mixedPrincipalBlockCylinderTransitionExceptionalBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S) :=
  Pi.borelSpace

local instance mixedPrincipalBlockCylinderTransitionNewExceptionalSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalNewExceptionalProduct S T) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance mixedPrincipalBlockCylinderTransitionNewExceptionalBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalNewExceptionalProduct S T) :=
  Pi.borelSpace

local instance mixedPrincipalBlockCylinderTransitionNewIntegralSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalNewIntegralProduct S T) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance mixedPrincipalBlockCylinderTransitionNewIntegralBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalNewIntegralProduct S T) :=
  Pi.borelSpace

local instance mixedPrincipalBlockCylinderTransitionTailSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalIntegralTail S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance mixedPrincipalBlockCylinderTransitionTailBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalIntegralTail S) :=
  Pi.borelSpace

local instance mixedPrincipalBlockCylinderTransitionMixedSecondCountable
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (V.FiniteAdelicSpecialOrthogonalMixedPrincipalBlock S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance mixedPrincipalBlockCylinderTransitionMixedBorelSpace
    (V : RationalQuadraticSpaceMatrix n)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicSpecialOrthogonalMixedPrincipalBlock S) :=
  Pi.borelSpace

/-! ## Exact index reindexings -/

private def exceptionalOldIndexEquiv
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    {v // v ∈ S} ≃ {v : {v // v ∈ T} // v.1 ∈ S} where
  toFun v := ⟨⟨v.1, hST v.2⟩, v.2⟩
  invFun v := ⟨v.1.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def exceptionalNewIndexEquiv
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    {v // v ∈ T \ S} ≃ {v : {v // v ∈ T} // v.1 ∉ S} where
  toFun v :=
    ⟨⟨v.1, (Finset.mem_sdiff.mp v.2).1⟩,
      (Finset.mem_sdiff.mp v.2).2⟩
  invFun v := ⟨v.1.1, Finset.mem_sdiff.mpr ⟨v.1.2, v.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def tailNewIndexEquiv
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    {v // v ∈ T \ S} ≃ {v : {v // v ∉ S} // v.1 ∈ T} where
  toFun v :=
    ⟨⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩,
      (Finset.mem_sdiff.mp v.2).1⟩
  invFun v := ⟨v.1.1, Finset.mem_sdiff.mpr ⟨v.2, v.1.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def tailCommonIndexEquiv
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    {v // v ∉ T} ≃ {v : {v // v ∉ S} // v.1 ∉ T} where
  toFun v := ⟨⟨v.1, fun hv => v.2 (hST hv)⟩, v.2⟩
  invFun v := ⟨v.1.1, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Exceptional and tail measure splittings -/

/-- The finite exceptional product at `T` splits into the old exceptional
product at `S` and the unrestricted product on the new coordinates `T \ S`. -/
theorem
    finiteAdelicSpecialOrthogonalExceptionalProductMeasure_map_transition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Measure.map
        (V.finiteAdelicSpecialOrthogonalExceptionalTransitionHomeomorph
          S T hST)
        (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure T) =
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
        (V.finiteAdelicSpecialOrthogonalNewExceptionalProductMeasure S T) := by
  let p : {v // v ∈ T} → Prop := fun v => v.1 ∈ S
  let oldReindex :=
    MeasurableEquiv.piCongrLeft
      (fun v : {v // v ∈ S} =>
        V.HeightOnePadicSpecialOrthogonalGroup v.1)
      (exceptionalOldIndexEquiv S T hST).symm
  let newReindex :=
    MeasurableEquiv.piCongrLeft
      (fun v : {v // v ∈ T \ S} =>
        V.HeightOnePadicSpecialOrthogonalGroup v.1)
      (exceptionalNewIndexEquiv S T).symm
  have hPart :=
    measurePreserving_piEquivPiSubtypeProd
      (fun v : {v // v ∈ T} =>
        V.heightOnePadicInvariantDifferentialGroupMeasure v.1)
      p
  have hOld :=
    measurePreserving_piCongrLeft
      (fun v : {v // v ∈ S} =>
        V.heightOnePadicInvariantDifferentialGroupMeasure v.1)
      (exceptionalOldIndexEquiv S T hST).symm
  have hNew :=
    measurePreserving_piCongrLeft
      (fun v : {v // v ∈ T \ S} =>
        V.heightOnePadicInvariantDifferentialGroupMeasure v.1)
      (exceptionalNewIndexEquiv S T).symm
  have hCombined := (hOld.prod hNew).comp hPart
  have hfun :
      (Prod.map oldReindex newReindex) ∘
          (MeasurableEquiv.piEquivPiSubtypeProd
            (fun v : {v // v ∈ T} =>
              V.HeightOnePadicSpecialOrthogonalGroup v.1)
            p) =
        ⇑(V.finiteAdelicSpecialOrthogonalExceptionalTransitionHomeomorph
          S T hST) := by
    funext g
    apply Prod.ext
    · funext v
      rfl
    · funext v
      rfl
  exact (congrArg (fun f => Measure.map f
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure T)) hfun).symm.trans
    hCombined.map_eq

/-- The normalized integral tail at `S` splits into the normalized finite
product on the new coordinates `T \ S` and the normalized common tail outside
`T`. -/
theorem
    finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure_map_transition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Measure.map
        (V.finiteAdelicSpecialOrthogonalIntegralTailTransitionHomeomorph
          S T hST)
        (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure S) =
      (V.finiteAdelicSpecialOrthogonalNewNormalizedIntegralProductMeasure
        S T).prod
        (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T) := by
  let (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
      IsProbabilityMeasure
        (V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure v) :=
    heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure_isProbability
      V v
  let p : {v // v ∉ S} → Prop := fun v => v.1 ∈ T
  let newReindex :
      ((v : {v : {v // v ∉ S} // p v}) →
          V.HeightOnePadicSpecialOrthogonalIntegralGroup v.1.1) ≃ᵐ
        ((v : {v // v ∈ T \ S}) →
          V.HeightOnePadicSpecialOrthogonalIntegralGroup v.1) :=
    MeasurableEquiv.piCongrLeft
      (fun v : {v // v ∈ T \ S} =>
        V.HeightOnePadicSpecialOrthogonalIntegralGroup v.1)
      (tailNewIndexEquiv S T).symm
  let commonReindex :
      ((v : {v : {v // v ∉ S} // ¬ p v}) →
          V.HeightOnePadicSpecialOrthogonalIntegralGroup v.1.1) ≃ᵐ
        ((v : {v // v ∉ T}) →
          V.HeightOnePadicSpecialOrthogonalIntegralGroup v.1) :=
    MeasurableEquiv.piCongrLeft
      (fun v : {v // v ∉ T} =>
        V.HeightOnePadicSpecialOrthogonalIntegralGroup v.1)
      (tailCommonIndexEquiv S T hST).symm
  have hPart :=
    Measure.measurePreserving_infinitePiEquivPiSubtypeProd
      (fun v : {v // v ∉ S} =>
        V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure v.1)
      p
  have hNew :
      MeasurePreserving newReindex
        (Measure.infinitePi fun
          v : {v : {v // v ∉ S} // p v} =>
            V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure
              v.1.1)
        (V.finiteAdelicSpecialOrthogonalNewNormalizedIntegralProductMeasure
          S T) := by
    refine ⟨newReindex.measurable, ?_⟩
    have h :=
      Measure.infinitePi_map_piCongrLeft
        (fun v : {v // v ∈ T \ S} =>
          V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure v.1)
        (tailNewIndexEquiv S T).symm
    exact h.trans (Measure.infinitePi_eq_pi (fun v : {v // v ∈ T \ S} =>
      V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure v.1))
  have hCommon :
      MeasurePreserving commonReindex
        (Measure.infinitePi fun
          v : {v : {v // v ∉ S} // ¬ p v} =>
            V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure
              v.1.1)
        (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T) := by
    refine ⟨commonReindex.measurable, ?_⟩
    have h :=
      Measure.infinitePi_map_piCongrLeft
        (fun v : {v // v ∉ T} =>
          V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure v.1)
        (tailCommonIndexEquiv S T hST).symm
    exact h
  have : SFinite (Measure.infinitePi fun v : {v : {v // v ∉ S} // p v} =>
      V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure v.1.1) :=
    @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)
  have : SFinite (Measure.infinitePi fun v : {v : {v // v ∉ S} // ¬ p v} =>
      V.heightOnePadicSpecialOrthogonalNormalizedIntegralMeasure v.1.1) :=
    @instSFiniteOfSigmaFinite _ _ _ (IsFiniteMeasure.toSigmaFinite _)
  have hCombined := (hNew.prod hCommon).comp hPart
  have hfun :
      (Prod.map newReindex commonReindex) ∘
          (MeasurableEquiv.piEquivPiSubtypeProd
            (fun v : {v // v ∉ S} =>
              V.HeightOnePadicSpecialOrthogonalIntegralGroup v.1)
            p) =
        ⇑(V.finiteAdelicSpecialOrthogonalIntegralTailTransitionHomeomorph
          S T hST) := by
    funext g
    apply Prod.ext
    · funext v
      rfl
    · funext v
      rfl
  exact (congrArg (fun f => Measure.map f
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure S)) hfun).symm.trans
    hCombined.map_eq

/-! ## Nested transition coordinates -/

/-- Split the `T` source coordinates and reassociate them as
`old exceptional × (new unrestricted × common tail)`. -/
def finiteAdelicSpecialOrthogonalLargerTransitionSourceHomeomorph
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    (V.FiniteAdelicSpecialOrthogonalExceptionalProduct T ×
        V.FiniteAdelicSpecialOrthogonalIntegralTail T) ≃ₜ
      (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S ×
        (V.FiniteAdelicSpecialOrthogonalNewExceptionalProduct S T ×
          V.FiniteAdelicSpecialOrthogonalIntegralTail T)) :=
  (Homeomorph.prodCongr
      (V.finiteAdelicSpecialOrthogonalExceptionalTransitionHomeomorph
        S T hST)
      (Homeomorph.refl _)).trans
    (Homeomorph.prodAssoc _ _ _)

/-- Split the `S` source tail as
`old exceptional × (new integral × common tail)`. -/
def finiteAdelicSpecialOrthogonalSmallerTransitionSourceHomeomorph
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S ×
        V.FiniteAdelicSpecialOrthogonalIntegralTail S) ≃ₜ
      (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S ×
        (V.FiniteAdelicSpecialOrthogonalNewIntegralProduct S T ×
          V.FiniteAdelicSpecialOrthogonalIntegralTail T)) :=
  Homeomorph.prodCongr
    (Homeomorph.refl _)
    (V.finiteAdelicSpecialOrthogonalIntegralTailTransitionHomeomorph
      S T hST)

/-- In nested transition coordinates, the conjugated mixed-block embedding is
the literal identity on old exceptional coordinates and the common tail, with
only the new integral coordinates included into the unrestricted groups. -/
theorem
    finiteAdelicSpecialOrthogonalTransitionSourceHomeomorph_exact
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T)
    (g :
      V.FiniteAdelicSpecialOrthogonalExceptionalProduct S ×
        V.FiniteAdelicSpecialOrthogonalIntegralTail S) :
    V.finiteAdelicSpecialOrthogonalLargerTransitionSourceHomeomorph
        S T hST
        (V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinateHom
          S T hST g) =
      V.finiteAdelicSpecialOrthogonalTransitionSourceInclusion S T
        (V.finiteAdelicSpecialOrthogonalSmallerTransitionSourceHomeomorph
          S T hST g) := by
  change
    let q :=
      (V.finiteAdelicSpecialOrthogonalExceptionalTransitionMulEquiv S T hST
          ((V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinateHom
            S T hST g).1),
        (V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinateHom
          S T hST g).2)
    (q.1.1, q.1.2, q.2) =
      _
  rw [
    V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinate_exact
      S T hST g]
  rfl

/-- The `T` exceptional/tail source measure becomes the literal nested product
of the old exceptional, new unrestricted, and common-tail measures. -/
theorem
    finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure_map_largerTransition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Measure.map
        (V.finiteAdelicSpecialOrthogonalLargerTransitionSourceHomeomorph
          S T hST)
        (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
          T) =
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
        ((V.finiteAdelicSpecialOrthogonalNewExceptionalProductMeasure S T).prod
          (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T)) := by
  let : SigmaFinite
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure T) :=
    finiteAdelicSpecialOrthogonalExceptionalProductMeasure_isSigmaFinite V T
  let : SFinite
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure T) := by
    infer_instance
  let : IsProbabilityMeasure
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T) :=
    finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure_isProbability
      V T
  let : IsZeroOrProbabilityMeasure
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T) := by
    infer_instance
  let : IsFiniteMeasure
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T) :=
    IsZeroOrProbabilityMeasure.toIsFiniteMeasure _
  let : SigmaFinite
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T) :=
    IsFiniteMeasure.toSigmaFinite _
  have hidTail :
      Measure.map (fun g => g)
          (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T) =
        V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T := by
    exact Measure.map_id
  have hAssoc :
      Measure.map
          (Homeomorph.prodAssoc
            (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S)
            (V.FiniteAdelicSpecialOrthogonalNewExceptionalProduct S T)
            (V.FiniteAdelicSpecialOrthogonalIntegralTail T))
          (((V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
              (V.finiteAdelicSpecialOrthogonalNewExceptionalProductMeasure
                S T)).prod
            (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T)) =
        (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
          ((V.finiteAdelicSpecialOrthogonalNewExceptionalProductMeasure
            S T).prod
            (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T)) := by
    exact Measure.prodAssoc_prod
  unfold
    finiteAdelicSpecialOrthogonalLargerTransitionSourceHomeomorph
    finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
  change
    Measure.map
        ((Homeomorph.prodAssoc
          (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S)
          (V.FiniteAdelicSpecialOrthogonalNewExceptionalProduct S T)
          (V.FiniteAdelicSpecialOrthogonalIntegralTail T)) ∘
          Prod.map
            (V.finiteAdelicSpecialOrthogonalExceptionalTransitionHomeomorph
              S T hST)
            (fun g => g))
        ((V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure T).prod
          (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T)) =
      _
  refine (Measure.map_map (by fun_prop) (by fun_prop)).symm.trans ?_
  refine (congrArg (Measure.map _)
    (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm).trans ?_
  exact (congrArg (Measure.map _) (congrArg₂ Measure.prod
    (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure_map_transition
      S T hST) hidTail)).trans hAssoc

/-- The `S` exceptional/tail source measure becomes the literal nested product
of the old exceptional, new normalized integral, and common-tail measures. -/
theorem
    finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure_map_smallerTransition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    Measure.map
        (V.finiteAdelicSpecialOrthogonalSmallerTransitionSourceHomeomorph
          S T hST)
        (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
          S) =
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
        ((V.finiteAdelicSpecialOrthogonalNewNormalizedIntegralProductMeasure
          S T).prod
          (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure T)) := by
  let : SigmaFinite
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S) :=
    finiteAdelicSpecialOrthogonalExceptionalProductMeasure_isSigmaFinite V S
  let : SFinite
      (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S) := by
    infer_instance
  let : IsProbabilityMeasure
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure S) :=
    finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure_isProbability
      V S
  let : IsZeroOrProbabilityMeasure
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure S) := by
    infer_instance
  let : IsFiniteMeasure
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure S) :=
    IsZeroOrProbabilityMeasure.toIsFiniteMeasure _
  let : SigmaFinite
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure S) :=
    IsFiniteMeasure.toSigmaFinite _
  have hid :
      Measure.map
          (Homeomorph.refl
            (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S))
          (V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S) =
        V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S := by
    exact Measure.map_id
  unfold
    finiteAdelicSpecialOrthogonalSmallerTransitionSourceHomeomorph
    finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
  refine (congrArg (fun f => Measure.map f _)
    (Homeomorph.coe_prodCongr _ _)).trans ?_
  exact (Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)).symm.trans
    (congrArg₂ Measure.prod hid
      (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure_map_transition
        S T hST))

/-- The conjugated exceptional/tail coordinate embedding is measurably
embedded; this follows directly by conjugating the genuine mixed-block
measurable embedding by the two direct source homeomorphisms. -/
theorem
    finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinate_measurableEmbedding
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    MeasurableEmbedding
      (V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinateHom
        S T hST) := by
  exact
      ((V.finiteAdelicSpecialOrthogonalExceptionalTailMixedHomeomorph T).symm
        |>.measurableEmbedding.comp
          ((V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionEmbedding_measurableEmbedding
              S T hST).comp
            (V.finiteAdelicSpecialOrthogonalExceptionalTailMixedHomeomorph S
              |>.measurableEmbedding)))

/-- The exact transition formula on the direct exceptional/tail source
carriers. -/
theorem
    finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure_comap_transition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
        T).comap
        (V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinateHom
          S T hST) =
      V.finiteAdelicSpecialOrthogonalTransitionVolume S T •
        V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
          S := by
  let larger :=
    V.finiteAdelicSpecialOrthogonalLargerTransitionSourceHomeomorph S T hST
  let smaller :=
    V.finiteAdelicSpecialOrthogonalSmallerTransitionSourceHomeomorph S T hST
  let coordinate :=
    V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinateHom
      S T hST
  let inclusion :=
    V.finiteAdelicSpecialOrthogonalTransitionSourceInclusion S T
  have hCoordinate : MeasurableEmbedding coordinate :=
    V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinate_measurableEmbedding
      S T hST
  have hInclusion : MeasurableEmbedding inclusion := by
    let hIdOld :=
      (MeasurableEquiv.refl
        (V.FiniteAdelicSpecialOrthogonalExceptionalProduct S))
        |>.measurableEmbedding
    let hIdTail :=
      (MeasurableEquiv.refl
        (V.FiniteAdelicSpecialOrthogonalIntegralTail T))
        |>.measurableEmbedding
    have hNewTail :=
      (V.finiteAdelicSpecialOrthogonalNewIntegralExceptionalInclusion_measurableEmbedding
        S T).prodMap hIdTail
    exact hIdOld.prodMap hNewTail
  have hfun : larger ∘ coordinate = inclusion ∘ smaller := by
    funext g
    exact
      V.finiteAdelicSpecialOrthogonalTransitionSourceHomeomorph_exact
        S T hST g
  calc
    (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
        T).comap coordinate =
        ((Measure.map larger
          (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
            T)).comap larger).comap coordinate :=
          (congrArg (Measure.comap coordinate)
            (larger.measurableEmbedding.comap_map _)).symm
    _ = (Measure.map larger
          (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
            T)).comap (larger ∘ coordinate) :=
          Measure.comap_comap
            hCoordinate.measurableSet_image'
            larger.injective
            larger.measurableEmbedding.measurableSet_image' _
    _ = (Measure.map larger
          (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
            T)).comap (inclusion ∘ smaller) :=
          congrArg (fun f => Measure.comap f (Measure.map larger
            (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
              T))) hfun
    _ = ((Measure.map larger
          (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
            T)).comap inclusion).comap smaller :=
          (Measure.comap_comap
            smaller.measurableEmbedding.measurableSet_image'
            hInclusion.injective
            hInclusion.measurableSet_image' _).symm
    _ = (((V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
            ((V.finiteAdelicSpecialOrthogonalNewExceptionalProductMeasure
              S T).prod
              (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure
                T))).comap inclusion).comap smaller :=
          congrArg (fun m => (m.comap inclusion).comap smaller)
            (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure_map_largerTransition
              S T hST)
    _ = (V.finiteAdelicSpecialOrthogonalTransitionVolume S T •
          ((V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
            ((V.finiteAdelicSpecialOrthogonalNewNormalizedIntegralProductMeasure
              S T).prod
              (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure
                T)))).comap smaller :=
          congrArg (Measure.comap smaller)
            (V.finiteAdelicSpecialOrthogonalTransitionSourceProduct_comap_eq_volume_smul
              S T)
    _ = V.finiteAdelicSpecialOrthogonalTransitionVolume S T •
          (((V.finiteAdelicSpecialOrthogonalExceptionalProductMeasure S).prod
            ((V.finiteAdelicSpecialOrthogonalNewNormalizedIntegralProductMeasure
              S T).prod
              (V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure
                T))).comap smaller) :=
          Measure.comap_smul _
    _ = V.finiteAdelicSpecialOrthogonalTransitionVolume S T •
        V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
          S :=
          congrArg (V.finiteAdelicSpecialOrthogonalTransitionVolume S T • ·)
            ((congrArg (Measure.comap smaller)
              (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure_map_smallerTransition
                S T hST).symm).trans
              (smaller.measurableEmbedding.comap_map _))

/-! ## Exact mixed-cylinder transition -/

/-- Comapping the `T` direct mixed-block cylinder along the literal
componentwise block embedding gives the literal transition volume times the
`S` cylinder. -/
theorem
    finiteAdelicSpecialOrthogonalMixedPrincipalBlockCylinderMeasure_comap_transition
    (V : RationalQuadraticSpaceMatrix n)
    (S T : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (hST : S ⊆ T) :
    (V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockCylinderMeasure T).comap
        (V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionEmbeddingHom
          S T hST) =
      V.finiteAdelicSpecialOrthogonalTransitionVolume S T •
        V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockCylinderMeasure S := by
  let sourceToMixedS :=
    V.finiteAdelicSpecialOrthogonalExceptionalTailMixedHomeomorph S
  let sourceToMixedT :=
    V.finiteAdelicSpecialOrthogonalExceptionalTailMixedHomeomorph T
  let embedding :=
    V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionEmbeddingHom
      S T hST
  let coordinate :=
    V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinateHom
      S T hST
  have hEmbedding : MeasurableEmbedding embedding :=
    V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionEmbedding_measurableEmbedding
      S T hST
  have hCoordinate : MeasurableEmbedding coordinate :=
    V.finiteAdelicSpecialOrthogonalMixedPrincipalBlockTransitionCoordinate_measurableEmbedding
      S T hST
  have hfun :
      embedding ∘ sourceToMixedS = sourceToMixedT ∘ coordinate := by
    funext g
    change
      embedding (sourceToMixedS g) =
        sourceToMixedT
          (sourceToMixedT.symm (embedding (sourceToMixedS g)))
    exact (sourceToMixedT.apply_symm_apply _).symm
  unfold finiteAdelicSpecialOrthogonalMixedPrincipalBlockCylinderMeasure
  calc
    (Measure.map sourceToMixedT
        (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
          T)).comap embedding =
        Measure.map sourceToMixedS
          (((Measure.map sourceToMixedT
              (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
                T)).comap embedding).comap sourceToMixedS) :=
          ((sourceToMixedS.measurableEmbedding.map_comap _).trans
            ((congrArg (Measure.restrict _) sourceToMixedS.surjective.range_eq).trans
              Measure.restrict_univ)).symm
    _ = Measure.map sourceToMixedS
          ((Measure.map sourceToMixedT
            (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
              T)).comap (embedding ∘ sourceToMixedS)) :=
          congrArg (Measure.map sourceToMixedS) (Measure.comap_comap
            sourceToMixedS.measurableEmbedding.measurableSet_image'
            hEmbedding.injective
            hEmbedding.measurableSet_image' _)
    _ = Measure.map sourceToMixedS
          ((Measure.map sourceToMixedT
            (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
              T)).comap (sourceToMixedT ∘ coordinate)) :=
          congrArg (fun f => Measure.map sourceToMixedS (Measure.comap f
            (Measure.map sourceToMixedT
              (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
                T)))) hfun
    _ = Measure.map sourceToMixedS
          (((Measure.map sourceToMixedT
            (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
              T)).comap sourceToMixedT).comap coordinate) :=
          congrArg (Measure.map sourceToMixedS) (Measure.comap_comap
            hCoordinate.measurableSet_image'
            sourceToMixedT.injective
            sourceToMixedT.measurableEmbedding.measurableSet_image' _).symm
    _ = Measure.map sourceToMixedS
          ((V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
            T).comap coordinate) :=
          congrArg (fun m => Measure.map sourceToMixedS (m.comap coordinate))
            (sourceToMixedT.measurableEmbedding.comap_map _)
    _ = Measure.map sourceToMixedS
          (V.finiteAdelicSpecialOrthogonalTransitionVolume S T •
            V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
              S) :=
          congrArg (Measure.map sourceToMixedS)
            (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure_comap_transition
              S T hST)
    _ = V.finiteAdelicSpecialOrthogonalTransitionVolume S T •
          Measure.map sourceToMixedS
            (V.finiteAdelicSpecialOrthogonalExceptionalTailCylinderSourceMeasure
              S) :=
          Measure.map_smul _
            sourceToMixedS.measurableEmbedding.measurable.aemeasurable

end RationalQuadraticSpaceMatrix
