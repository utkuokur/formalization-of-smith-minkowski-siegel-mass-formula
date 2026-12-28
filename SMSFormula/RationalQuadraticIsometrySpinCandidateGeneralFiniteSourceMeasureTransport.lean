import SMSFormula.RationalQuadraticIsometrySpinCandidateGeneralRawGoodTailTransport
import SMSFormula.RationalQuadraticIsometrySpinCandidateGeneralRawVolumeProductTransport

/-!
# Finite Spin source measures under an arbitrary rational isometry

The normalized infinite good tail has already been transported through the
canonical raw index `{v // v ∉ S}`.  Here the finite exceptional product is
treated in the same separated manner.  Each native exceptional product first
reindexes, for its own matrix only, to the canonical index `{v // v ∈ S}`.
The arbitrary-isometry Spin equivalence then acts fiberwise on those literal
raw primes, carrying the unnormalized local Haar product by the exact product
of reciprocal tangent moduli.

This keeps the exceptional scalar visible and avoids a cross-matrix dependent
Pi reindexing.  No genuine finite-adelic carrier, raw full Haar, quotient
measure, or Tamagawa value is asserted in this file.
-/

noncomputable section

open MeasureTheory PositiveDefiniteIntegralLattice
open scoped BigOperators ENNReal NNReal

namespace RationalQuadraticSpaceMatrix


variable {m : ℕ}
variable (W Z : RationalQuadraticSpaceMatrix (m + 1))
variable (e : W.quadraticForm.IsometryEquiv Z.quadraticForm)

local instance generalFiniteSourceDecidableEq :
    DecidableEq (IsDedekindDomain.HeightOneSpectrum ℤ) :=
  Classical.decEq _

local instance generalFiniteSourcePrimeFact
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    Fact (Nat.Prime (Rat.HeightOneSpectrum.primesEquiv v).1) :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩

local instance generalFiniteSourceGroupMeasurableSpace
    (V : RationalQuadraticSpaceMatrix (m + 1))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    MeasurableSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  borel _

local instance generalFiniteSourceGroupBorelSpace
    (V : RationalQuadraticSpaceMatrix (m + 1))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    BorelSpace (V.HeightOnePadicCliffordSpinCandidateGroup v) :=
  ⟨rfl⟩

local instance generalFiniteSourceGroupSecondCountable
    (V : RationalQuadraticSpaceMatrix (m + 1))
    (v : IsDedekindDomain.HeightOneSpectrum ℤ) :
    SecondCountableTopology (V.HeightOnePadicCliffordSpinCandidateGroup v) := by
  infer_instance

/-- The canonical finite set of literal exceptional places. -/
abbrev SpinCandidateRawExceptionalPlace
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :=
  {v : IsDedekindDomain.HeightOneSpectrum ℤ // v ∈ S}

/-- The canonical raw exceptional product for one rational quadratic matrix. -/
abbrev SpinCandidateRawExceptionalProduct
    (V : RationalQuadraticSpaceMatrix (m + 1))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :=
  (v : SpinCandidateRawExceptionalPlace S) →
    V.HeightOnePadicCliffordSpinCandidateGroup v.1

local instance generalFiniteSourceRawExceptionalProductBorelSpace
    (V : RationalQuadraticSpaceMatrix (m + 1))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace (V.SpinCandidateRawExceptionalProduct S) :=
  Pi.borelSpace

local instance generalFiniteSourceNativeExceptionalProductBorelSpace
    (V : RationalQuadraticSpaceMatrix (m + 1))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    BorelSpace
      (V.FiniteAdelicCliffordSpinCandidateAdmissibleExceptionalProduct S) :=
  Pi.borelSpace

/-- Once `S` contains the native admissible bad set, its normalized
exceptional-place index is canonically the literal finite set `S`. -/
def cliffordSpinCandidateAdmissibleExceptionalPlaceEquivRaw
    (V : RationalQuadraticSpaceMatrix (m + 1))
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hV : V.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    {v // v ∈ V.cliffordSpinCandidateAdmissibleExceptionalPlaces S} ≃
      SpinCandidateRawExceptionalPlace S where
  toFun v := ⟨v.1, by
    rcases Finset.mem_union.mp v.2 with hv | hv
    · exact hv
    · exact hV hv⟩
  invFun v := ⟨v.1, Finset.mem_union_left _ v.2⟩
  left_inv v := Subtype.ext rfl
  right_inv v := Subtype.ext rfl

/-- Reindex one native exceptional product to the canonical raw finite index.
This map mentions only one quadratic matrix. -/
def cliffordSpinCandidateAdmissibleExceptionalProductRawMeasurableEquiv
    (V : RationalQuadraticSpaceMatrix (m + 1))
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hV : V.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    V.FiniteAdelicCliffordSpinCandidateAdmissibleExceptionalProduct S ≃ᵐ
      V.SpinCandidateRawExceptionalProduct S :=
  let ι := V.cliffordSpinCandidateAdmissibleExceptionalPlaceEquivRaw hV
  (MeasurableEquiv.piCongrLeft
    (fun v : {v // v ∈
        V.cliffordSpinCandidateAdmissibleExceptionalPlaces S} ↦
      V.HeightOnePadicCliffordSpinCandidateGroup v.1)
    ι.symm).symm

/-- The finite product of the native unnormalized local Spin Haar measures on
the canonical raw exceptional index. -/
def spinCandidateRawExceptionalProductMeasure
    (V : RationalQuadraticSpaceMatrix (m + 1))
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure (V.SpinCandidateRawExceptionalProduct S) :=
  Measure.pi fun v : SpinCandidateRawExceptionalPlace S ↦
    V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1

/-- Same-matrix exceptional reindexing preserves the finite Haar product. -/
theorem cliffordSpinCandidateAdmissibleExceptionalProductRaw_measurePreserving
    (V : RationalQuadraticSpaceMatrix (m + 1))
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hV : V.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    MeasurePreserving
      (V.cliffordSpinCandidateAdmissibleExceptionalProductRawMeasurableEquiv hV)
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalProductMeasure S)
      (V.spinCandidateRawExceptionalProductMeasure S) := by
  let ι := V.cliffordSpinCandidateAdmissibleExceptionalPlaceEquivRaw hV
  let μ := fun v : {v // v ∈
      V.cliffordSpinCandidateAdmissibleExceptionalPlaces S} ↦
    V.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1
  let reindex :=
    (MeasurableEquiv.piCongrLeft
      (fun v : {v // v ∈
          V.cliffordSpinCandidateAdmissibleExceptionalPlaces S} ↦
        V.HeightOnePadicCliffordSpinCandidateGroup v.1)
      ι.symm).symm
  have hBack : MeasurePreserving reindex.symm
      (Measure.pi fun w : SpinCandidateRawExceptionalPlace S ↦ μ (ι.symm w))
      (Measure.pi μ) :=
    MeasureTheory.measurePreserving_piCongrLeft μ ι.symm
  have hForward : MeasurePreserving reindex
      (Measure.pi μ)
      (Measure.pi fun w : SpinCandidateRawExceptionalPlace S ↦ μ (ι.symm w)) :=
    MeasurePreserving.symm reindex.symm hBack
  exact hForward

/-- Product of the exact reciprocal p-adic tangent moduli over `S`. -/
def rationalIsometrySpinCandidateFiniteExceptionalModulus
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) : ℝ≥0 :=
  ∏ v : SpinCandidateRawExceptionalPlace S,
    ‖algebraMap ℚ ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1]
      (rationalIsometrySkewAdjointDetScalar W Z e)‖₊⁻¹

/-- Apply the unrestricted local Spin equivalence fiberwise on the canonical
raw exceptional index. -/
def rationalIsometrySpinCandidateRawExceptionalProductMeasurableEquiv
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    W.SpinCandidateRawExceptionalProduct S ≃ᵐ
      Z.SpinCandidateRawExceptionalProduct S :=
  MeasurableEquiv.piCongrRight fun v : SpinCandidateRawExceptionalPlace S ↦
    (rationalIsometrySpinCandidateContinuousMulEquiv
      W Z e ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1]).toMeasurableEquiv

/-- Abstract form of the fiberwise transport below: fiberwise measurable
equivalences carrying each source factor to a scalar multiple of the target
factor carry the finite product measure to the product of the scalars times
the target product. -/
private theorem map_piCongrRight_pi_eq_prod_smul_pi
    {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    {mX : ∀ i, MeasurableSpace (X i)} {mY : ∀ i, MeasurableSpace (Y i)}
    (μ : ∀ i, Measure (X i)) (ν : ∀ i, Measure (Y i))
    (hν : ∀ i, SigmaFinite (ν i)) (f : ∀ i, X i ≃ᵐ Y i) (q : ι → ℝ≥0)
    (h : ∀ i, Measure.map (f i) (μ i) = q i • ν i) :
    Measure.map (MeasurableEquiv.piCongrRight f) (Measure.pi μ) =
      ((∏ i, q i : ℝ≥0) : ℝ≥0∞) • Measure.pi ν := by
  have hσ (i : ι) : SigmaFinite (Measure.map (f i) (μ i)) := by
    rw [h i]
    infer_instance
  have hPiScalar : Measure.pi (fun i ↦ q i • ν i) =
      ((∏ i, q i : ℝ≥0) : ℝ≥0∞) • Measure.pi ν := by
    refine Measure.pi_eq fun s _ ↦ ?_
    rw [smul_apply, Measure.pi_pi]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [ENNReal.ofNNReal_finsetProd, Finset.prod_mul_distrib]
  exact (Measure.pi_map_pi fun i ↦ (f i).measurable.aemeasurable).trans
    ((congrArg Measure.pi (funext h)).trans hPiScalar)

/-- The canonical raw exceptional Haar product transports by precisely the
finite product of reciprocal local tangent moduli. -/
theorem map_rationalIsometrySpinCandidateRawExceptionalProductMeasure
    (S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)) :
    Measure.map
        (rationalIsometrySpinCandidateRawExceptionalProductMeasurableEquiv
          W Z e S)
        (W.spinCandidateRawExceptionalProductMeasure S) =
      (rationalIsometrySpinCandidateFiniteExceptionalModulus W Z e S : ℝ≥0∞) •
        Z.spinCandidateRawExceptionalProductMeasure S :=
  map_piCongrRight_pi_eq_prod_smul_pi
    (fun v : SpinCandidateRawExceptionalPlace S ↦
      W.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1)
    (fun v : SpinCandidateRawExceptionalPlace S ↦
      Z.heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure v.1)
    (fun v ↦
      heightOnePadicCliffordSpinCandidateChartGluedGroupMeasure_isSigmaFinite
        Z v.1)
    (fun v : SpinCandidateRawExceptionalPlace S ↦
      (rationalIsometrySpinCandidateContinuousMulEquiv
        W Z e ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1]).toMeasurableEquiv)
    (fun v : SpinCandidateRawExceptionalPlace S ↦
      ‖algebraMap ℚ ℚ_[(Rat.HeightOneSpectrum.primesEquiv v.1).1]
        (rationalIsometrySkewAdjointDetScalar W Z e)‖₊⁻¹)
    (fun v ↦ map_rationalIsometryPadicCliffordSpinCandidateChartGluedMeasure
      W Z e (Rat.HeightOneSpectrum.primesEquiv v.1).1)

/-- The exceptional Haar product times the normalized good-tail probability
on the two canonical raw place indices. -/
def spinCandidateRawExceptionalTailSourceMeasure
    (V : RationalQuadraticSpaceMatrix (m + 1))
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hV : V.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    Measure
      (V.SpinCandidateRawExceptionalProduct S × V.SpinCandidateRawGoodTail S) :=
  (V.spinCandidateRawExceptionalProductMeasure S).prod
    (V.spinCandidateRawGoodNormalizedTailMeasure hV)

/-- For one matrix, the native exceptional/tail source reindexes to the two
canonical raw place products. -/
def cliffordSpinCandidateAdmissibleExceptionalTailSourceRawMeasurableEquiv
    (V : RationalQuadraticSpaceMatrix (m + 1))
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hV : V.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    (V.FiniteAdelicCliffordSpinCandidateAdmissibleExceptionalProduct S ×
        V.FiniteAdelicCliffordSpinCandidateAdmissibleIntegralTail S) ≃ᵐ
      (V.SpinCandidateRawExceptionalProduct S ×
        V.SpinCandidateRawGoodTail S) :=
  MeasurableEquiv.prodCongr
    (V.cliffordSpinCandidateAdmissibleExceptionalProductRawMeasurableEquiv hV)
    (V.cliffordSpinCandidateAdmissibleIntegralTailRawGoodMeasurableEquiv hV)

/-- A probability measure is s-finite.  Stated over an abstract space, so
that no instance search runs on the large product carriers below. -/
private theorem sFinite_of_isProbabilityMeasure {X : Type*}
    {_ : MeasurableSpace X} (μ : Measure X) (h : IsProbabilityMeasure μ) :
    SFinite μ :=
  inferInstance

/-- An infinite product of probability measures is s-finite (abstract form,
see above). -/
private theorem sFinite_infinitePi_of_isProbabilityMeasure {ι : Type*}
    {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)} (μ : ∀ i, Measure (X i))
    (h : ∀ i, IsProbabilityMeasure (μ i)) :
    SFinite (Measure.infinitePi μ) :=
  inferInstance

/-- Abstract product step: two measure-preserving equivalences give a
measure-preserving product equivalence. -/
private theorem measurePreserving_prodCongr_of_sFinite
    {X₁ X₂ Y₁ Y₂ : Type*} {_ : MeasurableSpace X₁} {_ : MeasurableSpace X₂}
    {_ : MeasurableSpace Y₁} {_ : MeasurableSpace Y₂}
    {f : X₁ ≃ᵐ Y₁} {g : X₂ ≃ᵐ Y₂} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    {ν₁ : Measure Y₁} {ν₂ : Measure Y₂} (h₂ : SFinite μ₂)
    (hf : MeasurePreserving f μ₁ ν₁) (hg : MeasurePreserving g μ₂ ν₂) :
    MeasurePreserving (MeasurableEquiv.prodCongr f g) (μ₁.prod μ₂)
      (ν₁.prod ν₂) :=
  ⟨(MeasurableEquiv.prodCongr f g).measurable,
    (Measure.map_prod_map μ₁ μ₂ f.measurable g.measurable).symm.trans
      (congrArg₂ Measure.prod hf.map_eq hg.map_eq)⟩

/-- Abstract product step with a scalar on the first factor. -/
private theorem map_prodCongr_prod_eq_smul_prod
    {X₁ X₂ Y₁ Y₂ : Type*} {_ : MeasurableSpace X₁} {_ : MeasurableSpace X₂}
    {_ : MeasurableSpace Y₁} {_ : MeasurableSpace Y₂}
    {f : X₁ ≃ᵐ Y₁} {g : X₂ ≃ᵐ Y₂} {μ₁ : Measure X₁} {μ₂ : Measure X₂}
    {ν₁ : Measure Y₁} {ν₂ : Measure Y₂} (h₂ : SFinite μ₂) (k₂ : SFinite ν₂)
    {c : ℝ≥0∞} (hf : Measure.map f μ₁ = c • ν₁)
    (hg : MeasurePreserving g μ₂ ν₂) :
    Measure.map (MeasurableEquiv.prodCongr f g) (μ₁.prod μ₂) =
      c • ν₁.prod ν₂ :=
  (Measure.map_prod_map μ₁ μ₂ f.measurable g.measurable).symm.trans
    ((congrArg₂ Measure.prod hf hg.map_eq).trans (Measure.prod_smul_left c))

/-- Same-matrix passage from the native exceptional/tail source to the raw
middle source preserves its product measure exactly. -/
theorem
    cliffordSpinCandidateAdmissibleExceptionalTailSourceRaw_measurePreserving
    (V : RationalQuadraticSpaceMatrix (m + 1))
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hV : V.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    MeasurePreserving
      (V.cliffordSpinCandidateAdmissibleExceptionalTailSourceRawMeasurableEquiv hV)
      (V.finiteAdelicCliffordSpinCandidateAdmissibleExceptionalTailCylinderSourceMeasure
        S)
      (V.spinCandidateRawExceptionalTailSourceMeasure hV) :=
  measurePreserving_prodCongr_of_sFinite
    (sFinite_of_isProbabilityMeasure _
      (V.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralTailMeasure_isProbability
        S))
    (V.cliffordSpinCandidateAdmissibleExceptionalProductRaw_measurePreserving hV)
    (V.cliffordSpinCandidateAdmissibleIntegralTailRawGood_measurePreserving hV)

/-- The arbitrary isometry acts separately on the raw exceptional and raw
good products. -/
def rationalIsometrySpinCandidateRawExceptionalTailSourceMeasurableEquiv
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : IsHorizontalIntegralTailRationalIsometrySupport W Z e S)
    (hW : W.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S)
    (hZ : Z.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    (W.SpinCandidateRawExceptionalProduct S × W.SpinCandidateRawGoodTail S) ≃ᵐ
      (Z.SpinCandidateRawExceptionalProduct S × Z.SpinCandidateRawGoodTail S) :=
  MeasurableEquiv.prodCongr
    (rationalIsometrySpinCandidateRawExceptionalProductMeasurableEquiv W Z e S)
    (rationalIsometrySpinCandidateRawGoodTailMeasurableEquiv W Z e hS hW hZ)

/-- The complete raw exceptional/tail source transports by exactly the
supported product of reciprocal p-adic tangent moduli. -/
theorem map_rationalIsometrySpinCandidateRawExceptionalTailSourceMeasure
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : IsHorizontalIntegralTailRationalIsometrySupport W Z e S)
    (hW : W.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S)
    (hZ : Z.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    Measure.map
        (rationalIsometrySpinCandidateRawExceptionalTailSourceMeasurableEquiv
          W Z e hS hW hZ)
        (W.spinCandidateRawExceptionalTailSourceMeasure hW) =
      (rationalIsometrySpinCandidateFiniteExceptionalModulus W Z e S : ℝ≥0∞) •
        Z.spinCandidateRawExceptionalTailSourceMeasure hZ := by
  have hμT : SFinite (W.spinCandidateRawGoodNormalizedTailMeasure hW) :=
    sFinite_infinitePi_of_isProbabilityMeasure _ fun v ↦
      W.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralLocalFactorMeasure_isProbability
        S ⟨v.1,
          spinCandidateRawGoodPlace_not_mem_admissibleExceptionalPlaces W hW v⟩
  have hνT : SFinite (Z.spinCandidateRawGoodNormalizedTailMeasure hZ) :=
    sFinite_infinitePi_of_isProbabilityMeasure _ fun v ↦
      Z.finiteAdelicCliffordSpinCandidateAdmissibleNormalizedIntegralLocalFactorMeasure_isProbability
        S ⟨v.1,
          spinCandidateRawGoodPlace_not_mem_admissibleExceptionalPlaces Z hZ v⟩
  exact map_prodCongr_prod_eq_smul_prod hμT hνT
    (map_rationalIsometrySpinCandidateRawExceptionalProductMeasure W Z e S)
    (rationalIsometrySpinCandidateRawGoodTail_measurePreserving W Z e hS hW hZ)

/-- On a support containing both native bad sets, the raw inverse-volume
correction is exactly the ratio of the two coherent finite block weights. -/
theorem spinCandidateRawRationalIsometryInverseVolumeCorrection_eq_weightRatio
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : IsHorizontalIntegralTailRationalIsometrySupport W Z e S)
    (hW : W.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S)
    (hZ : Z.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    e.spinCandidateRawRationalIsometryInverseVolumeCorrection S =
      W.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S *
        (Z.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S)⁻¹ := by
  have hbad : e.spinCandidateRawRationalIsometryBadPlaces S = S := by
    unfold QuadraticMap.IsometryEquiv.spinCandidateRawRationalIsometryBadPlaces
    rw [Finset.union_eq_left.mpr hW, Finset.union_eq_left.mpr hZ,
      Finset.union_eq_left.mpr hS.2.2.1]
  unfold
    QuadraticMap.IsometryEquiv.spinCandidateRawRationalIsometryInverseVolumeCorrection
  rw [QuadraticMap.IsometryEquiv.sourceSpinCandidateRawRationalIsometryExceptionalInverseVolume,
    QuadraticMap.IsometryEquiv.targetSpinCandidateRawRationalIsometryExceptionalInverseVolume,
    hbad,
    ← W.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight_eq_prod_sdiff_badPlaces
      S,
    ← Z.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight_eq_prod_sdiff_badPlaces
      S]

/-- Equivalently, the source coherent weight is the raw correction times the
target coherent weight. -/
theorem finiteAdelicSpinCandidateSourceWeight_eq_correction_mul_targetWeight
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : IsHorizontalIntegralTailRationalIsometrySupport W Z e S)
    (hW : W.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S)
    (hZ : Z.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    W.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S =
      e.spinCandidateRawRationalIsometryInverseVolumeCorrection S *
        Z.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S := by
  rw [spinCandidateRawRationalIsometryInverseVolumeCorrection_eq_weightRatio
    W Z e hS hW hZ]
  rw [mul_assoc, ENNReal.inv_mul_cancel
    (Z.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight_ne_zero S)
    (Z.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight_ne_top S),
    mul_one]

/-- After inserting the coherent finite weights, the canonical raw source
transports by the raw product correction times the exact exceptional tangent
modulus. -/
theorem map_rationalIsometrySpinCandidateCoherentRawExceptionalTailSourceMeasure
    {S : Finset (IsDedekindDomain.HeightOneSpectrum ℤ)}
    (hS : IsHorizontalIntegralTailRationalIsometrySupport W Z e S)
    (hW : W.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S)
    (hZ : Z.cliffordSpinCandidateAdmissibleBadPlaces ⊆ S) :
    Measure.map
        (rationalIsometrySpinCandidateRawExceptionalTailSourceMeasurableEquiv
          W Z e hS hW hZ)
        (W.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S •
          W.spinCandidateRawExceptionalTailSourceMeasure hW) =
      (e.spinCandidateRawRationalIsometryInverseVolumeCorrection S *
          (rationalIsometrySpinCandidateFiniteExceptionalModulus W Z e S :
            ℝ≥0∞)) •
        (Z.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S •
          Z.spinCandidateRawExceptionalTailSourceMeasure hZ) := by
  rw [Measure.map_smul _
      (rationalIsometrySpinCandidateRawExceptionalTailSourceMeasurableEquiv
        W Z e hS hW hZ).measurable.aemeasurable,
    map_rationalIsometrySpinCandidateRawExceptionalTailSourceMeasure
      W Z e hS hW hZ]
  have hscalar :
      W.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S *
          (rationalIsometrySpinCandidateFiniteExceptionalModulus W Z e S :
            ℝ≥0∞) =
        (e.spinCandidateRawRationalIsometryInverseVolumeCorrection S *
            (rationalIsometrySpinCandidateFiniteExceptionalModulus W Z e S :
              ℝ≥0∞)) *
          Z.finiteAdelicCliffordSpinCandidateAdmissibleBlockWeight S := by
    rw [finiteAdelicSpinCandidateSourceWeight_eq_correction_mul_targetWeight
      W Z e hS hW hZ]
    ac_rfl
  simpa only [smul_smul] using congrArg
    (fun c : ℝ≥0∞ ↦ c • Z.spinCandidateRawExceptionalTailSourceMeasure hZ)
    hscalar

end RationalQuadraticSpaceMatrix
