import OMAStatements.S_mo_320464

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hirr
  rw [Finset.card_le_one]
  intro x hx y hy
  by_contra hne
  rw [Finset.mem_filter] at hx hy
  obtain ⟨_, hx0⟩ := hx
  obtain ⟨_, hy0⟩ := hy
  have hxr : Polynomial.IsRoot p x := hx0
  have h1 : (Polynomial.X - Polynomial.C x) ∣ p := (Polynomial.dvd_iff_isRoot).2 hxr
  obtain ⟨q, hq⟩ := h1
  have hqy : q.eval y = 0 := by
    have h0 : (y - x) * q.eval y = 0 := by
      have h2 : p.eval y = ((Polynomial.X - Polynomial.C x) * q).eval y := by rw [← hq]
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h2
      rw [hy0] at h2
      exact h2.symm
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h (sub_ne_zero.mpr (Ne.symm hne))
    · exact h
  have hqr : Polynomial.IsRoot q y := hqy
  have h3 : (Polynomial.X - Polynomial.C y) ∣ q := (Polynomial.dvd_iff_isRoot).2 hqr
  obtain ⟨r, hr⟩ := h3
  have hp : p = (Polynomial.X - Polynomial.C x) * ((Polynomial.X - Polynomial.C y) * r) := by
    rw [hq, hr]
  rcases hirr.isUnit_or_isUnit hp with hu | hu
  · obtain ⟨c, hc, heq⟩ := Polynomial.isUnit_iff.mp hu
    have h1' : (Polynomial.X - Polynomial.C x).natDegree = 1 := Polynomial.natDegree_X_sub_C x
    rw [← heq, Polynomial.natDegree_C] at h1'
    norm_num at h1'
  · obtain ⟨c, hc, heq⟩ := Polynomial.isUnit_iff.mp hu
    have h0 : ((Polynomial.X - Polynomial.C y) * r).eval y = 0 := by
      rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
        zero_mul]
    have hcc := congrArg (Polynomial.eval y) heq
    rw [Polynomial.eval_C, h0] at hcc
    rw [hcc] at hc
    have h01 := isUnit_zero_iff.mp hc
    norm_num at h01
