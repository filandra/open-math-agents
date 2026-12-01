import OMAStatements.S_mo_160673

open Matrix
open OMA.S_mo_160673

private abbrev X1 : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1

private lemma lasso_val (β : Fin 1 → ℝ) :
    lassoObj X1 (X1 *ᵥ (fun _ => (1:ℝ)) + fun _ => (0:ℝ)) 1 β
      = (1/2 : ℝ) * (1 - β 0) ^ 2 + |β 0| := by
  simp [lassoObj, X1, Matrix.mulVec, dotProduct, Fin.sum_univ_one] <;> norm_num

private lemma eq4 (j : Fin 1) :
    (1 / ((1:ℕ):ℝ)) * (X1ᵀ *ᵥ (X1 *ᵥ (fun _ => (0:ℝ))
        - (X1 *ᵥ (fun _ => (1:ℝ)) + fun _ => (0:ℝ)))) j
      + 1 * (fun _ => (1:ℝ)) j = 0 := by
  have h1 : X1 *ᵥ (fun _ => (0:ℝ)) - (X1 *ᵥ (fun _ => (1:ℝ)) + fun _ => (0:ℝ))
      = fun _ => (-1:ℝ) := by
    funext i
    simp [X1, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
  have h2 : X1ᵀ *ᵥ (fun _ => (-1:ℝ)) = fun _ => (-1:ℝ) := by
    funext i
    simp [X1, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply]
  simp only [h1, h2]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_160673.main := by
  refine ⟨1, 1, fun _ _ => 1, fun _ => 1, fun _ => 0, 1, Finset.univ, fun _ => 0, fun _ => 1, ?_⟩
  have key : ∀ β : Fin 1 → ℝ, (1/2 : ℝ) ≤ (1/2) * (1 - β 0) ^ 2 + |β 0| := by
    intro β
    have h1 : β 0 ≤ |β 0| := le_abs_self _
    have h2 : (1/2 : ℝ) * (1 - β 0) ^ 2 + β 0 = 1/2 + (β 0) ^ 2 / 2 := by ring
    have h3 : (0:ℝ) ≤ (β 0) ^ 2 := sq_nonneg _
    linarith
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · intro j
    exact ⟨fun _ => one_ne_zero, fun _ => Finset.mem_univ j⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj
      exact absurd (Finset.mem_univ j) hj
    · intro β _
      rw [lasso_val (fun _ => (0:ℝ)), lasso_val β]
      have h0 : (1/2:ℝ) * (1 - (0:ℝ))^2 + |(0:ℝ)| = 1/2 := by norm_num
      rw [h0]
      exact key β
    · intro i _
      exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h (lt_irrefl 0), fun _ => by norm_num⟩
    · intro j
      exact eq4 j
    · intro j hj
      exact absurd (Finset.mem_univ j) hj
    · intro i _
      simp
  · exact ⟨0, by simp⟩
