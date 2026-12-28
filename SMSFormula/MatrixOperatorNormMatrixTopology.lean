import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Instances.Matrix

/-!
# The `L^∞` operator norm on matrices with the matrix topology

`Matrix.linftyOpNormedAddCommGroup` (scope `Matrix.Norms.Operator`) carries the product
topology of `m → n → α`.  This is the matrix topology `instTopologicalSpaceMatrix` by
definition, but `instTopologicalSpaceMatrix` is built with `inferInstanceAs`, and instance
search does not unfold its auxiliary definition.  So structures built from the operator norm
(the norm of a submodule of matrices, normed spaces of continuous multilinear maps on it,
`modelWithCornersSelf`, `contDiffGroupoid`, Borel measures for the norm topology) do not match
objects built from the matrix topology (continuous linear equivalences, open partial
homeomorphisms, charted spaces).

This file gives the same norm with `instTopologicalSpaceMatrix` as its topology field.
`open scoped Matrix.Norms.OperatorMatrixTopology` installs it in place of
`open scoped Matrix.Norms.Operator` (normed group and normed space only).
-/

noncomputable section

namespace Matrix

variable {R m n α : Type*} [Fintype m] [Fintype n]

/-- The `L^∞` operator norm group `Matrix.linftyOpNormedAddCommGroup`, with the matrix
topology `instTopologicalSpaceMatrix` as its topology. -/
@[instance_reducible]
def linftyOpNormedAddCommGroupMatrixTopology [NormedAddCommGroup α] :
    NormedAddCommGroup (Matrix m n α) :=
  { Matrix.linftyOpNormedAddCommGroup with
    toMetricSpace := Matrix.linftyOpNormedAddCommGroup.toMetricSpace.replaceTopology
      (U := instTopologicalSpaceMatrix) rfl }

attribute [local instance] linftyOpNormedAddCommGroupMatrixTopology

/-- The normed space structure `Matrix.linftyOpNormedSpace` over
`linftyOpNormedAddCommGroupMatrixTopology`. -/
@[instance_reducible]
def linftyOpNormedSpaceMatrixTopology [NormedField R] [NormedAddCommGroup α]
    [NormedSpace R α] : NormedSpace R (Matrix m n α) :=
  { (Matrix.linftyOpNormedSpace :
      @NormedSpace R (Matrix m n α) _ Matrix.linftyOpSeminormedAddCommGroup) with }

namespace Norms.OperatorMatrixTopology

attribute [scoped instance] Matrix.linftyOpNormedAddCommGroupMatrixTopology
  Matrix.linftyOpNormedSpaceMatrixTopology

end Norms.OperatorMatrixTopology

end Matrix
