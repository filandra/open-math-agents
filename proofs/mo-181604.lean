import OMAStatements.S_mo_181604

theorem OMA.solution : type_of% @OMA.S_mo_181604.main := by
  intro V G C k hC hk
  have col_iff : ∀ n : ℕ, G.Colorable n ↔ ∃ f : V → Fin n, ∀ u v, G.Adj u v → f u ≠ f v := by
    intro n
    constructor
    · intro h; obtain ⟨c⟩ := h
      refine ⟨c.toFun, fun u v h => ?_⟩
      have h2 := c.map_rel' h
      simpa [SimpleGraph.completeGraph] using h2
    · intro ⟨f, hf⟩
      refine ⟨⟨f, fun h => ?_⟩⟩
      simpa [SimpleGraph.completeGraph] using hf _ _ h
  have key1 : ∀ a b : ℕ, a / k = b / k → Nat.dist a b < k := by
    intro a b hab
    have ha : a = k * (a / k) + a % k := (Nat.div_add_mod a k).symm
    have hb : b = k * (b / k) + b % k := (Nat.div_add_mod b k).symm
    have hra : a % k < k := Nat.mod_lt a hk
    have hrb : b % k < k := Nat.mod_lt b hk
    rw [Nat.dist, ha, hb, hab, Nat.add_sub_add_left, Nat.add_sub_add_left]
    omega
  constructor
  · intro ⟨c, hc⟩
    rw [col_iff]
    refine ⟨fun v => ⟨(c v).val / k, ?_⟩, ?_⟩
    · have h1 : (c v).val < C := (c v).isLt
      have h2 : (c v).val ≤ C - 1 := Nat.le_pred_of_lt h1
      exact Nat.lt_succ_of_le (Nat.div_le_div_right h2)
    · intro u v hAdj
      have hd := hc u v hAdj
      intro heq
      have heq2 : (c u).val / k = (c v).val / k := by
        have h3 := congrArg Fin.val heq
        simpa using h3
      have h4 := key1 _ _ heq2
      omega
  · intro h
    rw [col_iff] at h
    obtain ⟨col, hcol⟩ := h
    refine ⟨fun v => ⟨k * (col v).val, ?_⟩, ?_⟩
    · have h1 : (col v).val < (C - 1) / k + 1 := (col v).isLt
      have h2 : (col v).val ≤ (C - 1) / k := Nat.le_of_lt_succ h1
      have h3 : k * (col v).val ≤ k * ((C - 1) / k) := Nat.mul_le_mul_left k h2
      have h4 : k * ((C - 1) / k) ≤ C - 1 := Nat.mul_div_le (C - 1) k
      exact Nat.lt_of_le_of_lt (h3.trans h4) (Nat.sub_lt hC Nat.one_pos)
    · intro u v hAdj
      have hne : col u ≠ col v := hcol u v hAdj
      have hvne : (col u).val ≠ (col v).val := fun h => hne (Fin.ext h)
      have hd1 : 1 ≤ Nat.dist (col u).val (col v).val := by
        rcases Nat.eq_zero_or_pos (Nat.dist (col u).val (col v).val) with h0 | h0
        · exfalso
          apply hvne
          have : Nat.dist (col u).val (col v).val = 0 := h0
          rw [Nat.dist] at this
          omega
        · exact h0
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * Nat.dist (col u).val (col v).val := Nat.mul_le_mul_left k hd1
        _ = Nat.dist (k * (col u).val) (k * (col v).val) := (Nat.dist_mul_left k _ _).symm
