import OMAStatements.S_mo_262557

open OMA.S_mo_262557

/-- The permutation of ℤ fixing evens and shifting odds by 2. -/
def beta : Equiv.Perm ℤ where
  toFun := fun n => if Even n then n else n + 2
  invFun := fun n => if Even n then n else n - 2
  left_inv := by
    intro n
    by_cases h : Even n
    · simp [h]
    · have h2 : ¬Even (n + 2) := by rw [Int.even_add]; simp [h, even_two_mul]
      simp [h, h2]
  right_inv := by
    intro n
    by_cases h : Even n
    · simp [h]
    · have h2 : ¬Even (n - 2) := by
        rw [show n - 2 = n + (-2) from by ring, Int.even_add]; simp [h, even_two_mul, even_neg]
      simp [h, h2]

lemma beta_apply (n : ℤ) : beta n = if Even n then n else n + 2 := rfl
lemma beta_inv_apply (n : ℤ) : beta⁻¹ n = if Even n then n else n - 2 := rfl

lemma not_even_add_two {x : ℤ} (h : ¬Even x) : ¬Even (x + 2) := by
  rw [Int.even_add]; simp [h, even_two_mul]

lemma not_even_sub_two {x : ℤ} (h : ¬Even x) : ¬Even (x - 2) := by
  rw [show x - 2 = x + (-2) from by ring, Int.even_add]; simp [h, even_two_mul, even_neg]

lemma beta_zpow_apply (k : ℤ) (x : ℤ) : (beta ^ k) x = if Even x then x else x + 2 * k := by
  have H : ∀ n : ℕ, (∀ x : ℤ, (beta ^ (n : ℤ)) x = if Even x then x else x + 2 * (n : ℤ)) ∧
      (∀ x : ℤ, (beta ^ (-(n : ℤ))) x = if Even x then x else x + 2 * (-(n : ℤ))) := by
    intro n
    induction n with
    | zero => constructor <;> intro x <;> by_cases h : Even x <;> simp [h]
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      refine ⟨?_, ?_⟩
      · intro x
        rw [show ((n.succ : ℕ) : ℤ) = (n : ℤ) + 1 from by push_cast; ring, zpow_add, zpow_one,
          Equiv.Perm.mul_apply, ih1, beta_apply]
        by_cases hx : Even x
        · simp [hx]
        · simp [hx, not_even_add_two hx]; ring
      · intro x
        rw [show (-(n.succ : ℕ) : ℤ) = -(n : ℤ) + -1 from by push_cast; ring, zpow_add, zpow_neg_one,
          Equiv.Perm.mul_apply, ih2, beta_inv_apply]
        by_cases hx : Even x
        · simp [hx]
        · simp [hx, not_even_sub_two hx]; ring
  by_cases hk : (0 : ℤ) ≤ k
  · lift k to ℕ using hk with n hn
    exact (H n).1 x
  · lift (-k) to ℕ using (neg_nonneg.mpr (by linarith)) with n hn
    have hk2 : k = -(n : ℤ) := by linarith [hn]
    rw [hk2]; exact (H n).2 x

lemma beta_zpow_even (k : ℤ) (x : ℤ) : Even ((beta ^ k) x) ↔ Even x := by
  rw [beta_zpow_apply]
  by_cases h : Even x
  · simp [h]
  · rw [if_neg h, Int.even_add]; simp [h, even_two_mul]

lemma negPerm_inv : (Equiv.neg ℤ : Equiv.Perm ℤ)⁻¹ = Equiv.neg ℤ := by ext y; simp

lemma neg_zpow_apply (k : ℤ) (x : ℤ) :
    ((Equiv.neg ℤ : Equiv.Perm ℤ) ^ k) x = if Even k then x else -x := by
  have H : ∀ n : ℕ, (∀ x : ℤ, ((Equiv.neg ℤ : Equiv.Perm ℤ) ^ (n : ℤ)) x = if Even (n : ℤ) then x else -x) ∧
      (∀ x : ℤ, ((Equiv.neg ℤ : Equiv.Perm ℤ) ^ (-(n : ℤ))) x = if Even (-(n : ℤ)) then x else -x) := by
    intro n
    induction n with
    | zero =>
      have h0 : Even (0 : ℤ) := by decide
      constructor <;> intro x <;> simp [h0]
    | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hcast : ((n.succ : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      have hcast' : (-(n.succ : ℕ) : ℤ) = -((n : ℤ) + 1) := by push_cast; ring
      by_cases hn : Even (n : ℤ)
      · have ih1' : ∀ x : ℤ, ((Equiv.neg ℤ : Equiv.Perm ℤ) ^ (n : ℤ)) x = x := by
          intro x; rw [ih1 x, if_pos hn]
        have ih2' : ∀ x : ℤ, ((Equiv.neg ℤ : Equiv.Perm ℤ) ^ (-(n : ℤ))) x = x := by
          intro x; rw [ih2 x, if_pos (even_neg.mpr hn)]
        have hne : ¬Even ((n : ℤ) + 1) := by rw [Int.even_add_one]; simp [hn]
        have hne' : ¬Even (-(n : ℤ) + -1) := by
          rw [show -(n : ℤ) + -1 = -((n : ℤ) + 1) from by ring, even_neg, Int.even_add_one]; simp [hn]
        refine ⟨?_, ?_⟩
        · intro x
          rw [hcast, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih1', Equiv.neg_apply, if_neg hne]
        · intro x
          rw [hcast', show -((n : ℤ) + 1) = -(n : ℤ) + -1 from by ring, zpow_add, zpow_neg_one,
            negPerm_inv, Equiv.Perm.mul_apply, ih2', Equiv.neg_apply, if_neg hne']
      · have ih1' : ∀ x : ℤ, ((Equiv.neg ℤ : Equiv.Perm ℤ) ^ (n : ℤ)) x = -x := by
          intro x; rw [ih1 x, if_neg hn]
        have ih2' : ∀ x : ℤ, ((Equiv.neg ℤ : Equiv.Perm ℤ) ^ (-(n : ℤ))) x = -x := by
          intro x; rw [ih2 x, if_neg (fun hh => hn (even_neg.mp hh))]
        have hne : Even ((n : ℤ) + 1) := by rw [Int.even_add_one]; simp [hn]
        have hne' : Even (-(n : ℤ) + -1) := by
          rw [show -(n : ℤ) + -1 = -((n : ℤ) + 1) from by ring, even_neg, Int.even_add_one]; simp [hn]
        refine ⟨?_, ?_⟩
        · intro x
          rw [hcast, zpow_add, zpow_one, Equiv.Perm.mul_apply, ih1', Equiv.neg_apply, if_pos hne,
            neg_neg]
        · intro x
          rw [hcast', show -((n : ℤ) + 1) = -(n : ℤ) + -1 from by ring, zpow_add, zpow_neg_one,
            negPerm_inv, Equiv.Perm.mul_apply, ih2', Equiv.neg_apply, if_pos hne', neg_neg]
  by_cases hk : (0 : ℤ) ≤ k
  · lift k to ℕ using hk with n hn
    exact (H n).1 x
  · lift (-k) to ℕ using (neg_nonneg.mpr (by linarith)) with n hn
    have hk2 : k = -(n : ℤ) := by linarith [hn]
    rw [hk2]; exact (H n).2 x

theorem OMA.solution : type_of% @OMA.S_mo_262557.main := by
  refine ⟨Equiv.neg ℤ, beta, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp
  · rw [beta_apply]; exact if_pos (show Even (0 : ℤ) from by decide)
  · intro n m m'
    simp only [neg_zpow_apply]
    have hp : Even ((beta ^ m) n) ↔ Even n := beta_zpow_even m n
    by_cases hn : Even n
    · simp [hn, hp.mpr hn]
    · have hp' : ¬Even ((beta ^ m) n) := fun h => hn (hp.mp h)
      simp only [hn, if_false, hp', if_false]
      ring
  · intro m n n'
    simp only [beta_zpow_apply, neg_zpow_apply]
    have hnn : Even (n + n') ↔ (Even n ↔ Even n') := Int.even_add
    by_cases hn : Even n
    · by_cases hn' : Even n'
      · have he : Even (n + n') := by rw [hnn]; simp [hn, hn']
        simp only [he, if_true, hn, if_true, hn', if_true]
      · have he : ¬Even (n + n') := by rw [hnn]; simp [hn, hn']
        simp only [he, if_false, hn, if_true, hn', if_false]
        ring
    · by_cases hn' : Even n'
      · have he : ¬Even (n + n') := by rw [hnn]; simp [hn, hn']
        simp only [he, if_false, hn, if_false, hn', if_true]
        ring
      · have he : Even (n + n') := by rw [hnn]; simp [hn, hn']
        simp only [he, if_true, hn, if_false, hn', if_false]
        ring
  · intro h
    unfold IsListed at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h1' := congrFun h1 1; simp at h1'
    · have h1' := congrFun h1 1; simp at h1'
    · have h2' := congrFun h2 1
      rw [beta_apply] at h2'
      have h1odd : ¬Even (1 : ℤ) := by decide
      simp [h1odd] at h2'
    · have h2' := congrFun h2 1
      rw [beta_apply] at h2'
      have h1odd : ¬Even (1 : ℤ) := by decide
      simp [h1odd] at h2'
