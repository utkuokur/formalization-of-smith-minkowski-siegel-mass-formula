import SMSFormula.RationalCliffordGeneralSpinFiniteAdelicLocalCompactness
import SMSFormula.RationalCliffordSpinCandidatePlacewiseSpinorNormContinuity
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The Borel structure on full adelic intrinsic general Spin

Full adelic intrinsic `GSpin` carries the Borel measurable structure of its
finite-coordinate topology.  This file declares that global instance and the
explicit second-countability, Polish and standard-Borel witnesses next to the
topology and local compactness of the group, so that consumers do not import
the quotient pushforward or the horizontal measurable descent for them.
-/

noncomputable section

open PositiveDefiniteIntegralLattice

namespace RationalQuadraticSpaceMatrix

variable {n : ℕ} (V : RationalQuadraticSpaceMatrix n)

section MeasurableStructure

open MeasureTheory

/-- The full-adelic intrinsic general-Spin carrier uses its finite-coordinate
Borel measurable structure. -/
instance fullAdelicCliffordGeneralSpinGroupMeasurableSpace :
    MeasurableSpace V.FullAdelicCliffordGeneralSpinGroup :=
  borel V.FullAdelicCliffordGeneralSpinGroup

instance fullAdelicCliffordGeneralSpinGroupBorelSpace :
    BorelSpace V.FullAdelicCliffordGeneralSpinGroup :=
  ⟨rfl⟩

end MeasurableStructure

section SecondCountable


/-- A witness that full-adelic intrinsic general Spin is second countable in
its finite-coordinate topology.  It is not a global instance; the quotient
Borel comparison and the Polish witness below use it explicitly. -/
theorem fullAdelicCliffordGeneralSpinGroupSecondCountableTopology :
    SecondCountableTopology V.FullAdelicCliffordGeneralSpinGroup := by
  let : T2Space RationalFiniteAdele := RestrictedProduct.instT2Space
  let : T2Space RationalInfiniteAdele :=
    rationalInfiniteAdeleHomeomorphReal.symm.t2Space
  let : T2Space RationalAdele := by
    change T2Space (RationalInfiniteAdele × RationalFiniteAdele)
    infer_instance
  let hCoeff : SecondCountableTopology (Finset (Fin n) → RationalAdele) :=
    TopologicalSpace.instSecondCountableTopologyForallOfCountable
  let := hCoeff
  let hCoeffPair : SecondCountableTopology
      ((Finset (Fin n) → RationalAdele) ×
        (Finset (Fin n) → RationalAdele)) :=
    @TopologicalSpace.instSecondCountableTopologyProd _ _ _ _ hCoeff hCoeff
  let : SecondCountableTopology RationalAdeleᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isEmbedding.secondCountableTopology
  let : SecondCountableTopology (RationalAdele × RationalAdeleᵐᵒᵖ) :=
    inferInstance
  let hUnits : SecondCountableTopology RationalAdeleˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let := hCoeffPair
  let := hUnits
  let hCliffordUnits : SecondCountableTopology
      (((Finset (Fin n) → RationalAdele) ×
          (Finset (Fin n) → RationalAdele)) × RationalAdeleˣ) :=
    @TopologicalSpace.instSecondCountableTopologyProd _ _ _ _
      hCoeffPair hUnits
  let hSO : SecondCountableTopology V.FullAdelicSpecialOrthogonalGroup :=
    V.fullAdelicSpecialOrthogonalGroupRealFiniteContinuousEquiv.toHomeomorph
      |>.isEmbedding.secondCountableTopology
  let hClosed : SecondCountableTopology
      (V.CliffordGeneralSpinClosedCoordinateSpace RationalAdele) :=
    @TopologicalSpace.instSecondCountableTopologyProd _ _ _ _
      hCliffordUnits hSO
  let := hClosed
  exact V.cliffordGeneralSpinClosedCoordinateMap_isClosedEmbedding RationalAdele
    |>.isEmbedding.secondCountableTopology

end SecondCountable

section Polish

open MeasureTheory
open MeasurableSpace
open Filter
open scoped ProbabilityTheory Uniformity

/-- Full adelic intrinsic `GSpin` is Polish for its existing finite-coordinate
topology.  The right uniformity is complete by local compactness, while the
existing adelic Borel comparison supplies second countability. -/
theorem
    fullAdelicCliffordGeneralSpinGroupPolishSpaceForMeasurableDescent :
    PolishSpace V.FullAdelicCliffordGeneralSpinGroup := by
  let : T2Space RationalFiniteAdele := RestrictedProduct.instT2Space
  let : T2Space RationalInfiniteAdele :=
    rationalInfiniteAdeleHomeomorphReal.symm.t2Space
  let : T2Space RationalAdele := by
    change T2Space (RationalInfiniteAdele × RationalFiniteAdele)
    infer_instance
  let : SecondCountableTopology V.FullAdelicCliffordGeneralSpinGroup :=
    V.fullAdelicCliffordGeneralSpinGroupSecondCountableTopology
  let : UniformSpace V.FullAdelicCliffordGeneralSpinGroup :=
    IsTopologicalGroup.rightUniformSpace _
  let : IsRightUniformGroup V.FullAdelicCliffordGeneralSpinGroup := ⟨rfl⟩
  let : FirstCountableTopology V.FullAdelicCliffordGeneralSpinGroup :=
    TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _
  let : CompleteSpace V.FullAdelicCliffordGeneralSpinGroup :=
    IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace _
  have : (𝓤 V.FullAdelicCliffordGeneralSpinGroup).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_one'
      V.FullAdelicCliffordGeneralSpinGroup]
    exact Filter.comap.isCountablyGenerated _ _
  let : T1Space V.FullAdelicCliffordGeneralSpinGroup := T2Space.t1Space
  let : T0Space V.FullAdelicCliffordGeneralSpinGroup := T1Space.t0Space
  let : TopologicalSpace.IsCompletelyMetrizableSpace
      V.FullAdelicCliffordGeneralSpinGroup :=
    TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
  exact {}

/-- The existing Borel measurable structure on full adelic intrinsic `GSpin`
is standard Borel. -/
theorem
    fullAdelicCliffordGeneralSpinGroupStandardBorelSpaceForMeasurableDescent :
    StandardBorelSpace V.FullAdelicCliffordGeneralSpinGroup := by
  let : PolishSpace V.FullAdelicCliffordGeneralSpinGroup :=
    V.fullAdelicCliffordGeneralSpinGroupPolishSpaceForMeasurableDescent
  infer_instance

end Polish

end RationalQuadraticSpaceMatrix
