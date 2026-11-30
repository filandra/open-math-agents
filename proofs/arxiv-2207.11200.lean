import OMAStatements.S_arxiv_2207_11200

open Matrix OMA.S_arxiv_2207_11200

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11200.main := by
  intro R _ _ a
  have part1 : ∀ m r : ℕ, Recurs a m r → (hankel a m r).det = 0 := by
    intro m r hrec
    obtain ⟨c, hc⟩ := hrec
    apply Matrix.det_eq_zero_of_not_linearIndependent_rows
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    set g : Fin (r + 1) → R := Fin.lastCases (-1) c with hg_def
    have hrow : (hankel a m r) (Fin.last r)
        = ∑ l : Fin r, c l • (hankel a m r) l.castSucc := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hankel, Fin.val_last,
        Fin.val_castSucc]
      rw [show m + r + j.val = m + j.val + r by ring, hc (m + j.val) (Nat.le_add_right m j.val)]
      exact Finset.sum_congr rfl fun l _ => by
        rw [show m + j.val + l.val = m + l.val + j.val by ring]
    have hsum : ∑ i : Fin (r + 1), g i • (hankel a m r) i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [hg_def, Fin.lastCases_last, Fin.lastCases_castSucc, hrow]
      calc (∑ l : Fin r, c l • (hankel a m r) l.castSucc)
            + (-1 : R) • (∑ l : Fin r, c l • (hankel a m r) l.castSucc)
          = (1 : R) • (∑ l : Fin r, c l • (hankel a m r) l.castSucc)
            + (-1 : R) • (∑ l : Fin r, c l • (hankel a m r) l.castSucc) := by rw [one_smul]
        _ = (1 + -1 : R) • (∑ l : Fin r, c l • (hankel a m r) l.castSucc) :=
            (add_smul 1 (-1) _).symm
        _ = 0 := by rw [add_neg_cancel, zero_smul]
    have h0 := hli g hsum (Fin.last r)
    simp only [hg_def, Fin.lastCases_last] at h0
    exact one_ne_zero (neg_eq_zero.mp h0)
  refine ⟨part1, ?_⟩
  intro hnv hrec
  obtain ⟨r, hrec⟩ := hrec
  rcases Nat.lt_or_ge r 2 with hr | hr
  · have h01 : r = 0 ∨ r = 1 := by omega
    have h0 := hnv 2 (by norm_num)
    apply h0
    rcases h01 with rfl | rfl
    · obtain ⟨c, hc⟩ := hrec
      have haz : ∀ t : ℕ, 2 ≤ t → a t = 0 := by
        intro t ht
        have h := hc t ht
        simpa using h
      have hrow0 : ∀ i j : Fin 3, hankel a 2 2 i j = 0 := by
        intro i j
        simp only [hankel]
        exact haz (2 + i.val + j.val) (by omega)
      apply Matrix.det_eq_zero_of_not_linearIndependent_rows
      intro hli
      rw [Fintype.linearIndependent_iff] at hli
      have hsum : ∑ i : Fin 3, (![1, 0, 0] : Fin 3 → R) i • (hankel a 2 2) i = 0 := by
        funext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hrow0]
        simp
      have h1 := hli _ hsum 0
      simp at h1
    · obtain ⟨c, hc⟩ := hrec
      have hrec1 : ∀ t : ℕ, 2 ≤ t → a (t + 1) = c 0 * a t := by
        intro t ht
        have h := hc t ht
        simpa [Fin.sum_univ_one] using h
      apply Matrix.det_eq_zero_of_not_linearIndependent_rows
      intro hli
      rw [Fintype.linearIndependent_iff] at hli
      set g : Fin 3 → R := ![0, c 0, -1] with hg_def
      have hsum : ∑ i : Fin 3, g i • (hankel a 2 2) i = 0 := by
        funext j
        simp only [hg_def, Fin.sum_univ_three, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply, hankel, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.val_zero,
          Fin.val_one, Fin.val_two]
        norm_num
        rw [show (4:ℕ) + j.val = 3 + j.val + 1 by omega, hrec1 (3 + j.val) (by omega)]
        ring
      have h1 := hli g hsum 2
      simp only [hg_def, Matrix.cons_val_two] at h1
      exact one_ne_zero (neg_eq_zero.mp h1)
  · exact hnv r hr (part1 2 r hrec)
