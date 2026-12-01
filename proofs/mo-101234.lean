import OMAStatements.S_mo_101234

open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_101234.main := by
  refine ⟨?_, ?_⟩
  · intro n A v ρ hA hv hρ h i j
    have hne : ρ * v j ≠ 0 := mul_ne_zero hρ.ne' (hv j).ne'
    have hA' : ∀ k, A j k ≠ 0 := fun k => (hA j k).ne'
    have hsumj : ∑ k, A j k * v k = ρ * v j := by
      have h' := congrFun h j
      rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at h'
      exact h'
    have hsumi : ∑ k, A i k * v k = ρ * v i := by
      have h' := congrFun h i
      rw [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul] at h'
      exact h'
    refine ⟨fun k => A j k * v k / (ρ * v j), ?_, ?_, ?_⟩
    · intro k
      exact div_pos (mul_pos (hA j k) (hv k)) (mul_pos hρ (hv j))
    · dsimp only
      rw [← Finset.sum_div, hsumj]
      exact (div_eq_iff hne).2 (one_mul _).symm
    · dsimp only
      have hterm : ∀ k, A j k * v k / (ρ * v j) * (A i k / A j k) = A i k * v k / (ρ * v j) := by
        intro k
        rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hne (hA' k)), div_mul_eq_mul_div,
          eq_comm, div_eq_iff hne]
        ring
      simp only [hterm]
      rw [← Finset.sum_div, hsumi, div_eq_iff (hv j).ne', div_mul_eq_mul_div, eq_comm,
        div_eq_iff hne]
      ring
  · intro ρ T hρ hT
    have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
    have h1T : 0 < 1 + T := add_pos zero_lt_one hT0
    have hc0 : 0 < ρ / (1 + T) := div_pos hρ h1T
    have hcr : ρ / (1 + T) * (1 + T) = ρ := div_mul_cancel₀ ρ h1T.ne'
    have hr : ∀ i : Fin 2, 0 < ![1, T] i := by
      intro i
      fin_cases i <;> simp [hT0]
    have hsum : ∑ k : Fin 2, ![1, T] k = 1 + T := by simp [Fin.sum_univ_two]
    refine ⟨(fun i j => (ρ / (1 + T)) * ![1, T] i : Matrix (Fin 2) (Fin 2) ℝ), ![1, T], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      exact mul_pos hc0 (hr i)
    · exact hr
    · funext i
      have key : ((ρ / (1 + T)) * ![1, T] i) * (1 + T) = ρ * ![1, T] i := by
        have e : ((ρ / (1 + T)) * ![1, T] i) * (1 + T)
            = (ρ / (1 + T) * (1 + T)) * ![1, T] i := by ring
        rw [e, hcr]
      simp only [Pi.smul_apply, smul_eq_mul]
      show (∑ j : Fin 2, ((ρ / (1 + T)) * ![1, T] i) * ![1, T] j) = ρ * ![1, T] i
      rw [← Finset.mul_sum, hsum]
      exact key
    · funext i j
      show (∑ k : Fin 2, ((ρ / (1 + T)) * ![1, T] i) * ((ρ / (1 + T)) * ![1, T] k))
          = ρ * ((ρ / (1 + T)) * ![1, T] i)
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, hcr]
      ring
    · rfl
    · rfl
