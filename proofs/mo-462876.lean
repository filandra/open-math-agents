import OMAStatements.S_mo_462876

open OMA.S_mo_462876
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_462876.main := by
  refine ⟨?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [A]
  · have h2 : (C (2:ℚ)) = (2 : ℚ[X]) := rfl
    rw [h2]
    show (Matrix.charmatrix A).det = _
    rw [Matrix.det_fin_two]
    simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.map_apply, A]
    ring
