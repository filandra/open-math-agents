import OMAStatements.S_mo_124111

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_124111.main := by
  intro n hn p hm hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · -- n = 1
    have hc : p.coeff 1 = 1 := by rw [← hd]; exact hm.coeff_natDegree
    have e : ∀ x : ℝ, p.eval x = p.coeff 0 + x := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hd]
      simp [Finset.sum_range_succ, hc]
    by_contra h
    push Not at h
    have h1 : |p.eval 1| < 1 := by simpa using h 1 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    have h2 : |p.eval (-1)| < 1 := by simpa using h (-1) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    obtain ⟨a1, b1⟩ := abs_lt.mp h1
    obtain ⟨a2, b2⟩ := abs_lt.mp h2
    have key : p.eval 1 - p.eval (-1) = 2 := by simp only [e]; ring
    linarith
  · -- n = 2
    have hc : p.coeff 2 = 1 := by rw [← hd]; exact hm.coeff_natDegree
    have e : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x + x ^ 2 := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hd]
      simp [Finset.sum_range_succ, hc]
    by_contra h
    push Not at h
    have h1 : |p.eval 1| < 1 / 2 := by simpa using h 1 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    have h0 : |p.eval 0| < 1 / 2 := by simpa using h 0 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    have h2 : |p.eval (-1)| < 1 / 2 := by simpa using h (-1) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩)
    obtain ⟨a1, b1⟩ := abs_lt.mp h1
    obtain ⟨a0, b0⟩ := abs_lt.mp h0
    obtain ⟨a2, b2⟩ := abs_lt.mp h2
    have key : p.eval 1 - 2 * p.eval 0 + p.eval (-1) = 2 := by simp only [e]; ring
    linarith
  · -- n = 3
    have hc : p.coeff 3 = 1 := by rw [← hd]; exact hm.coeff_natDegree
    have e : ∀ x : ℝ, p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 + x ^ 3 := by
      intro x
      rw [Polynomial.eval_eq_sum_range, hd]
      simp [Finset.sum_range_succ, hc]
    by_contra h
    push Not at h
    have h1 : |p.eval 1| < 1 / 4 := by
      have := h 1 (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩); norm_num at this; exact this
    have h2 : |p.eval (1 / 2)| < 1 / 4 := by
      have := h (1 / 2) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩); norm_num at this; exact this
    have h3 : |p.eval (-(1 / 2))| < 1 / 4 := by
      have := h (-(1 / 2)) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩); norm_num at this; exact this
    have h4 : |p.eval (-1)| < 1 / 4 := by
      have := h (-1) (Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩); norm_num at this; exact this
    obtain ⟨a1, b1⟩ := abs_lt.mp h1
    obtain ⟨a2, b2⟩ := abs_lt.mp h2
    obtain ⟨a3, b3⟩ := abs_lt.mp h3
    obtain ⟨a4, b4⟩ := abs_lt.mp h4
    have key : (2 / 3 : ℝ) * p.eval 1 - (4 / 3) * p.eval (1 / 2) + (4 / 3) * p.eval (-(1 / 2))
        - (2 / 3) * p.eval (-1) = 1 := by
      simp only [e]; ring
    linarith
