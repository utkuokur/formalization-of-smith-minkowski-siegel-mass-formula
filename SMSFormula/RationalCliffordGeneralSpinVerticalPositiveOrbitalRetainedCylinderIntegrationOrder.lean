import SMSFormula.RationalCliffordGeneralSpinVerticalPositiveOrbitalRetainedOuterProductReassociation

/-!
# Identify the retained cylinder integration order

The retained vertical source has already been expanded in the only order in
which the definition-only good-tail lift is used safely: the normalized Spin
tail is outside the `SO`-indexed central fiber, and the differential scalar
tail is inside it.  This file identifies the result of that ordered integral
with the horizontal reassociation-kernel bind.
-/

noncomputable section

open MeasureTheory Measure
open PositiveDefiniteIntegralLattice
open scoped ENNReal ProbabilityTheory

namespace PositiveDefiniteIntegralLattice

variable {r : ℕ}


local instance retainedCylinderOrderDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance retainedCylinderOrderPrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

noncomputable local instance retainedCylinderOrderPadicSOMeasurableSpace
    (L : PositiveDefiniteIntegralLattice (r + 2)) (p : ℕ) [Fact (Nat.Prime p)] :
    MeasurableSpace
      (L.rationalQuadraticSpaceMatrix.specialOrthogonalMatrixGroup ℚ_[p]) :=
  L.rationalQuadraticSpaceMatrix.padicSpecialOrthogonalGroupMeasurableSpace_spinorNorm p

noncomputable local instance retainedCylinderOrderPadicSOBorelSpace
    (L : PositiveDefiniteIntegralLattice (r + 2)) (p : ℕ) [Fact (Nat.Prime p)] :
    BorelSpace
      (L.rationalQuadraticSpaceMatrix.specialOrthogonalMatrixGroup ℚ_[p]) :=
  L.rationalQuadraticSpaceMatrix.padicSpecialOrthogonalGroupBorelSpace_spinorNorm p

noncomputable local instance retainedCylinderOrderHeightOneSOMeasurableSpace
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace
      (L.rationalQuadraticSpaceMatrix.HeightOnePadicSpecialOrthogonalGroup v) :=
  L.rationalQuadraticSpaceMatrix.padicSpecialOrthogonalGroupMeasurableSpace_spinorNorm
    (Rat.HeightOneSpectrum.primesEquiv v).1

noncomputable local instance retainedCylinderOrderHeightOneSOBorelSpace
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace
      (L.rationalQuadraticSpaceMatrix.HeightOnePadicSpecialOrthogonalGroup v) :=
  L.rationalQuadraticSpaceMatrix.padicSpecialOrthogonalGroupBorelSpace_spinorNorm
    (Rat.HeightOneSpectrum.primesEquiv v).1

local instance retainedCylinderOrderHeightOneSOSecondCountable
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology
      (L.rationalQuadraticSpaceMatrix.HeightOnePadicSpecialOrthogonalGroup v) :=
  PositiveDefiniteIntegralLattice.padicCayleySpecialOrthogonalGroup_secondCountable
    L.rationalQuadraticSpaceMatrix.pairingMatrix
    (Rat.HeightOneSpectrum.primesEquiv v).1

local instance retainedCylinderOrderIntegralSOFactorBorelSpace
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : {v // v ∉ S}) :
    BorelSpace
      (L.rationalQuadraticSpaceMatrix.HeightOnePadicSpecialOrthogonalIntegralGroup v.1) :=
  Subtype.borelSpace _

local instance retainedCylinderOrderIntegralSOFactorSecondCountable
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (v : {v // v ∉ S}) :
    SecondCountableTopology
      (L.rationalQuadraticSpaceMatrix.HeightOnePadicSpecialOrthogonalIntegralGroup v.1) :=
  TopologicalSpace.Subtype.secondCountableTopology _

local instance retainedCylinderOrderIntegralSOTailSecondCountable
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    SecondCountableTopology
      (L.rationalQuadraticSpaceMatrix.FiniteAdelicSpecialOrthogonalIntegralTail S) :=
  TopologicalSpace.instSecondCountableTopologyForallOfCountable

local instance retainedCylinderOrderIntegralSOTailBorelSpace
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (L.rationalQuadraticSpaceMatrix.FiniteAdelicSpecialOrthogonalIntegralTail S) :=
  Pi.borelSpace

/-- Abstract form of the triple parallel bind below (abstract types, so that
neither instance search nor rewriting runs on the large carriers). -/
private theorem parallelComp_parallelComp_bind_prod_prod
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type*}
    {_ : MeasurableSpace A₁} {_ : MeasurableSpace A₂} {_ : MeasurableSpace A₃}
    {_ : MeasurableSpace B₁} {_ : MeasurableSpace B₂} {_ : MeasurableSpace B₃}
    {κ₁ : ProbabilityTheory.Kernel A₁ B₁} {κ₂ : ProbabilityTheory.Kernel A₂ B₂}
    {κ₃ : ProbabilityTheory.Kernel A₃ B₃}
    (hκ₁ : ProbabilityTheory.IsSFiniteKernel κ₁)
    (hκ₂ : ProbabilityTheory.IsSFiniteKernel κ₂)
    (hκ₃ : ProbabilityTheory.IsSFiniteKernel κ₃)
    {μ₁ : Measure A₁} {μ₂ : Measure A₂} {μ₃ : Measure A₃}
    (hμ₁ : SFinite μ₁) (hμ₂ : SFinite μ₂) (hμ₃ : SFinite μ₃)
    {ν₁ : Measure B₁} {ν₃ : Measure B₃}
    (h₁ : κ₁ ∘ₘ μ₁ = ν₁) (h₃ : κ₃ ∘ₘ μ₃ = ν₃) :
    (κ₁ ∥ₖ (κ₂ ∥ₖ κ₃)) ∘ₘ (μ₁.prod (μ₂.prod μ₃)) =
      ν₁.prod ((κ₂ ∘ₘ μ₂).prod ν₃) := by
  rw [parallelComp_bind_prod κ₁ (κ₂ ∥ₖ κ₃) μ₁ (μ₂.prod μ₃),
    parallelComp_bind_prod κ₂ κ₃ μ₂ μ₃, h₁, h₃]

/-- Abstract form: the integral over a triple product is the iterated
integral. -/
private theorem lintegral_prod_prod_eq_iterated
    {X Y Z : Type*} {_ : MeasurableSpace X} {_ : MeasurableSpace Y}
    {_ : MeasurableSpace Z} (μ : Measure X) {ν : Measure Y} {ρ : Measure Z}
    (hν : SFinite ν) (hρ : SFinite ρ) {f : X × Y × Z → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ w, f w ∂(μ.prod (ν.prod ρ)) = ∫⁻ x, ∫⁻ y, ∫⁻ z, f (x, y, z) ∂ρ ∂ν ∂μ := by
  rw [lintegral_prod _ hf.aemeasurable]
  exact lintegral_congr fun x ↦
    lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable

/-- Abstract form: a kernel bind of s-finite data is s-finite. -/
private theorem sFinite_comp_of_isSFiniteKernel {X Y : Type*}
    {_ : MeasurableSpace X} {_ : MeasurableSpace Y}
    {κ : ProbabilityTheory.Kernel X Y} {μ : Measure X}
    (hκ : ProbabilityTheory.IsSFiniteKernel κ) (hμ : SFinite μ) :
    SFinite (κ ∘ₘ μ) :=
  inferInstance

/-- Abstract form: a probability measure is s-finite. -/
private theorem sFinite_of_isProbabilityMeasure {X : Type*}
    {_ : MeasurableSpace X} {μ : Measure X} (h : IsProbabilityMeasure μ) :
    SFinite μ :=
  inferInstance

/-- The horizontal reassociation bind is exactly the product measure exposed
by the retained outer integral: real differential/Spin pair, exceptional
reassociation bind, and normalized horizontal `GSpin` tail. -/
theorem cliffordGeneralSpinHorizontalReassociationBind_eq_retainedProducts
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    let V := L.rationalQuadraticSpaceMatrix
    let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
    let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
    let μR :=
      RationalQuadraticSpaceMatrix.realUnitSquareIdentityChartAmbientSourceMeasure.prod
        V.realCliffordSpinCandidateIdentityChartSourceMeasure
    let μES := V.cliffordGeneralSpinHorizontalExceptionalSOChartSourceMeasure B
    let κE := L.cliffordGeneralSpinHorizontalExceptionalDifferentialPairKernel B
    let μG := V.cliffordGeneralSpinHorizontalNormalizedIntegralTailMeasure E
    L.cliffordGeneralSpinHorizontalDifferentialSOChartReassociationKernel S ∘ₘ
        V.cliffordGeneralSpinHorizontalFullSOChartSourceMeasure B =
      μR.prod ((κE ∘ₘ μES).prod μG) := by
  dsimp only
  let V := L.rationalQuadraticSpaceMatrix
  let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
  let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
  let μSpinR := V.realCliffordSpinCandidateIdentityChartSourceMeasure
  let μES := V.cliffordGeneralSpinHorizontalExceptionalSOChartSourceMeasure B
  let μSO := V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure B
  let κR := L.cliffordGeneralSpinHorizontalRealDifferentialPairKernel
  let κE := L.cliffordGeneralSpinHorizontalExceptionalDifferentialPairKernel B
  let κT := L.cliffordGeneralSpinHorizontalIntegralCentralFiberTailKernelAtSO
    E
    (L.cliffordGeneralSpinHorizontalCentralFiberExceptionalPlaces_good_admissible
      (insert RationalQuadraticSpaceMatrix.rationalIdeleDyadicPlace S))
    (L.cliffordGeneralSpinHorizontalCentralFiberExceptionalPlaces_good_odd
      (insert RationalQuadraticSpaceMatrix.rationalIdeleDyadicPlace S))
  let μR :=
    RationalQuadraticSpaceMatrix.realUnitSquareIdentityChartAmbientSourceMeasure.prod μSpinR
  let μG := V.cliffordGeneralSpinHorizontalNormalizedIntegralTailMeasure E
  let realSpinChart := V.realCliffordSpinCandidateIdentityChart
  have : SigmaFinite V.realCliffordSpinCandidateIdentityChartTargetMeasure :=
    V.realCliffordSpinCandidateIdentityChartTargetMeasure_sigmaFinite
  have hSpinR : SigmaFinite μSpinR := by
    rw [show μSpinR = V.realCliffordSpinCandidateIdentityChartSourceMeasure by rfl,
      RationalQuadraticSpaceMatrix.realCliffordSpinCandidateIdentityChartSourceMeasure]
    exact realSpinChart.toHomeomorphSourceTarget.symm.toMeasurableEquiv.sigmaFinite_map
  have hES : SigmaFinite μES := by infer_instance
  have hSO : SigmaFinite μSO := IsFiniteMeasure.toSigmaFinite _
  have hκR : ProbabilityTheory.IsSFiniteKernel κR := by
    unfold κR cliffordGeneralSpinHorizontalRealDifferentialPairKernel
    infer_instance
  have hκE : ProbabilityTheory.IsSFiniteKernel κE := by
    unfold κE cliffordGeneralSpinHorizontalExceptionalDifferentialPairKernel
    infer_instance
  have hκT : ProbabilityTheory.IsSFiniteKernel κT :=
    have : ProbabilityTheory.IsMarkovKernel κT :=
      L.cliffordGeneralSpinHorizontalIntegralCentralFiberTailKernelAtSO_isMarkov E _ _
    inferInstance
  have hR : κR ∘ₘ μSpinR = μR :=
    L.cliffordGeneralSpinHorizontalRealDifferentialPairKernel_comp_spinMeasure
  have hT : κT ∘ₘ μSO = μG :=
    L.cliffordGeneralSpinHorizontalIntegralCentralFiberTailKernelAtSO_comp_normalizedSO_canonical
      (insert RationalQuadraticSpaceMatrix.rationalIdeleDyadicPlace S)
  change (κR ∥ₖ (κE ∥ₖ κT)) ∘ₘ (μSpinR.prod (μES.prod μSO)) =
    μR.prod ((κE ∘ₘ μES).prod μG)
  exact parallelComp_parallelComp_bind_prod_prod hκR hκE hκT
    (@instSFiniteOfSigmaFinite _ _ _ hSpinR) (@instSFiniteOfSigmaFinite _ _ _ hES)
    (@instSFiniteOfSigmaFinite _ _ _ hSO) hR hT

/-- The ordered retained-cylinder integral is the horizontal differential
reassociation bind.  It is used in place of a global map through the
definition-only good-tail lift, which is not available. -/
theorem lintegral_cliffordGeneralSpinVerticalRetainedCylinderIntegrationOrder
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (f : L.rationalQuadraticSpaceMatrix
        |>.CliffordGeneralSpinHorizontalRealFiniteChartSplitSource
          (L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S) → ENNReal)
    (hf : Measurable f) :
    let V := L.rationalQuadraticSpaceMatrix
    let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
    let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
    let μR :=
      RationalQuadraticSpaceMatrix.realUnitSquareIdentityChartAmbientSourceMeasure.prod
        V.realCliffordSpinCandidateIdentityChartSourceMeasure
    let μE :=
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure B).restrict
        (V.retainedSpinExceptionalIdentityCarrier B)
    let μA :=
      RationalQuadraticSpaceMatrix.rationalIdeleDifferentialExceptionalSquareChartSourceMeasure B
    let μSpin :=
      V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure B
    let μSO := V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure B
    let μScalar :=
      RationalQuadraticSpaceMatrix.rationalIdeleDifferentialNormalizedIntegralTailMeasure B
    let pairE := L.cliffordGeneralSpinVerticalRetainedExceptionalDifferentialPairMap S
    let g := L.cliffordGeneralSpinHorizontalIntegralCentralFiberTailLift E
      (L.cliffordGeneralSpinHorizontalCentralFiberExceptionalPlaces_good_admissible
        (insert RationalQuadraticSpaceMatrix.rationalIdeleDyadicPlace S))
      (L.cliffordGeneralSpinHorizontalCentralFiberExceptionalPlaces_good_odd
        (insert RationalQuadraticSpaceMatrix.rationalIdeleDyadicPlace S))
    (∫⁻ zR, ∫⁻ uE, ∫⁻ aE, ∫⁻ u, ∫⁻ q, ∫⁻ a,
        f (zR, pairE (uE, aE), fun v =>
          V.padicCliffordGeneralSpinHorizontalIntegralScalarHom E v (a v) *
            L.retainedIntegralSpinTailAction S u v * g q v)
      ∂μScalar ∂μSO ∂μSpin ∂μA ∂μE ∂μR) =
      ∫⁻ w, f w
        ∂(L.cliffordGeneralSpinHorizontalDifferentialSOChartReassociationKernel S ∘ₘ
          V.cliffordGeneralSpinHorizontalFullSOChartSourceMeasure B) := by
  dsimp only
  let V := L.rationalQuadraticSpaceMatrix
  let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
  let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
  let μR :=
    RationalQuadraticSpaceMatrix.realUnitSquareIdentityChartAmbientSourceMeasure.prod
      V.realCliffordSpinCandidateIdentityChartSourceMeasure
  let μES := V.cliffordGeneralSpinHorizontalExceptionalSOChartSourceMeasure B
  let κE := L.cliffordGeneralSpinHorizontalExceptionalDifferentialPairKernel B
  let μG := V.cliffordGeneralSpinHorizontalNormalizedIntegralTailMeasure E
  have hES : SigmaFinite μES := by infer_instance
  have hκE : ProbabilityTheory.IsSFiniteKernel κE := by
    unfold κE cliffordGeneralSpinHorizontalExceptionalDifferentialPairKernel
    infer_instance
  have hG : IsProbabilityMeasure μG :=
    V.cliffordGeneralSpinHorizontalNormalizedIntegralTailMeasure_isProbability E
  exact (L.lintegral_cliffordGeneralSpinVerticalRetainedOuterProductReassociation S f hf).trans
    ((lintegral_prod_prod_eq_iterated μR
        (sFinite_comp_of_isSFiniteKernel hκE (@instSFiniteOfSigmaFinite _ _ _ hES))
        (sFinite_of_isProbabilityMeasure hG) hf).symm.trans
      (congrArg (fun μ ↦ ∫⁻ w, f w ∂μ)
        (L.cliffordGeneralSpinHorizontalReassociationBind_eq_retainedProducts S).symm))

/-- Mapping the ordered horizontal reassociation bind into intrinsic
full-adelic `GSpin` gives the already calibrated differential cylinder. -/
theorem map_cliffordGeneralSpinHorizontalReassociationBind_eq_fullAdelicCylinder
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    let V := L.rationalQuadraticSpaceMatrix
    let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
    let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
    Measure.map
        (V.cliffordGeneralSpinHorizontalRealFiniteSplitToFullAdelic E)
        (L.cliffordGeneralSpinHorizontalDifferentialSOChartReassociationKernel S ∘ₘ
          V.cliffordGeneralSpinHorizontalFullSOChartSourceMeasure B) =
      L.cliffordGeneralSpinHorizontalDifferentialCentralExtensionFullAdelicCylinderMeasure S := by
  dsimp only
  let V := L.rationalQuadraticSpaceMatrix
  let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
  let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
  let κ := L.cliffordGeneralSpinHorizontalDifferentialSOChartReassociationKernel S
  let μ := V.cliffordGeneralSpinHorizontalFullSOChartSourceMeasure B
  let F := V.cliffordGeneralSpinHorizontalRealFiniteSplitToFullAdelic E
  let η := ProbabilityTheory.Kernel.comap
    (L.fullAdelicDifferentialCentralFiberKernelAtSORestrictIdentityChart E)
    (V.cliffordGeneralSpinHorizontalFullSOChartToAmbient B)
    (V.measurable_cliffordGeneralSpinHorizontalFullSOChartToAmbient B)
  have hF : Measurable F :=
    V.measurable_cliffordGeneralSpinHorizontalRealFiniteSplitToFullAdelic E
  have hpoint : κ.map F = η := ProbabilityTheory.Kernel.ext fun x ↦
    (ProbabilityTheory.Kernel.map_apply κ hF x).trans
      (L.map_cliffordGeneralSpinHorizontalDifferentialSOChartReassociationKernel_apply S x)
  exact (Measure.map_comp μ κ hF).trans ((congrArg (fun k : ProbabilityTheory.Kernel _ _ ↦ k ∘ₘ μ) hpoint).trans
    (L.comap_fullAdelicDifferentialCentralFiberKernelAtSORestrictIdentityChart_comp_fullSOChartSourceMeasure
      S))

/-- Full-adelic form of the ordered retained-cylinder reassociation.  Every
real, exceptional, scalar-tail, Spin-tail, and `SO`-tail coordinate is
absorbed by the differential cylinder, with coefficient one. -/
theorem lintegral_cliffordGeneralSpinVerticalRetainedCylinderIntegrationOrder_fullAdelic
    (L : PositiveDefiniteIntegralLattice (r + 2))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ))
    (f : L.rationalQuadraticSpaceMatrix.FullAdelicCliffordGeneralSpinGroup → ENNReal)
    (hf : Measurable f) :
    let V := L.rationalQuadraticSpaceMatrix
    let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
    let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
    let μR :=
      RationalQuadraticSpaceMatrix.realUnitSquareIdentityChartAmbientSourceMeasure.prod
        V.realCliffordSpinCandidateIdentityChartSourceMeasure
    let μE :=
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure B).restrict
        (V.retainedSpinExceptionalIdentityCarrier B)
    let μA :=
      RationalQuadraticSpaceMatrix.rationalIdeleDifferentialExceptionalSquareChartSourceMeasure B
    let μSpin :=
      V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure B
    let μSO := V.finiteAdelicSpecialOrthogonalNormalizedIntegralTailMeasure B
    let μScalar :=
      RationalQuadraticSpaceMatrix.rationalIdeleDifferentialNormalizedIntegralTailMeasure B
    let pairE := L.cliffordGeneralSpinVerticalRetainedExceptionalDifferentialPairMap S
    let g := L.cliffordGeneralSpinHorizontalIntegralCentralFiberTailLift E
      (L.cliffordGeneralSpinHorizontalCentralFiberExceptionalPlaces_good_admissible
        (insert RationalQuadraticSpaceMatrix.rationalIdeleDyadicPlace S))
      (L.cliffordGeneralSpinHorizontalCentralFiberExceptionalPlaces_good_odd
        (insert RationalQuadraticSpaceMatrix.rationalIdeleDyadicPlace S))
    let toFull := V.cliffordGeneralSpinHorizontalRealFiniteSplitToFullAdelic E
    (∫⁻ zR, ∫⁻ uE, ∫⁻ aE, ∫⁻ u, ∫⁻ q, ∫⁻ a,
        f (toFull (zR, pairE (uE, aE), fun v =>
          V.padicCliffordGeneralSpinHorizontalIntegralScalarHom E v (a v) *
            L.retainedIntegralSpinTailAction S u v * g q v))
      ∂μScalar ∂μSO ∂μSpin ∂μA ∂μE ∂μR) =
      ∫⁻ w, f w
        ∂L.cliffordGeneralSpinHorizontalDifferentialCentralExtensionFullAdelicCylinderMeasure
          S := by
  dsimp only
  let V := L.rationalQuadraticSpaceMatrix
  let E := L.cliffordGeneralSpinHorizontalCentralExtensionExceptionalPlaces S
  let B := E ∪ V.cliffordGeneralSpinHorizontalIntegralBadPlaces
  let μ :=
    L.cliffordGeneralSpinHorizontalDifferentialSOChartReassociationKernel S ∘ₘ
      V.cliffordGeneralSpinHorizontalFullSOChartSourceMeasure B
  let toFull := V.cliffordGeneralSpinHorizontalRealFiniteSplitToFullAdelic E
  have htoFull : Measurable toFull :=
    V.measurable_cliffordGeneralSpinHorizontalRealFiniteSplitToFullAdelic E
  have hordered :=
    L.lintegral_cliffordGeneralSpinVerticalRetainedCylinderIntegrationOrder S
      (fun w => f (toFull w)) (hf.comp htoFull)
  rw [hordered]
  rw [← lintegral_map hf htoFull]
  rw [L.map_cliffordGeneralSpinHorizontalReassociationBind_eq_fullAdelicCylinder S]

end PositiveDefiniteIntegralLattice

end
