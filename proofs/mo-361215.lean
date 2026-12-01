import OMAStatements.S_mo_361215

open Classical

namespace Part

/-- The subtype of `a`-element finsets. -/
def S (a : ℕ) := {A : Finset ℕ // A.card = a}

instance (a : ℕ) : Nonempty (S a) := ⟨⟨Finset.range a, by simp⟩⟩

instance (a : ℕ) : Countable (S a) := inferInstanceAs (Countable {A : Finset ℕ // A.card = a})

noncomputable def enum (a : ℕ) : ℕ → S a := (exists_surjective_nat (S a)).choose

lemma enum_spec (a : ℕ) : Function.Surjective (enum a) :=
  (exists_surjective_nat (S a)).choose_spec

noncomputable def f (a : ℕ) (i : ℕ) : Finset ℕ := (enum a i).val

lemma f_card (a i : ℕ) : (f a i).card = a := (enum a i).property

lemma f_surj (a : ℕ) (A : Finset ℕ) (hA : A.card = a) : ∃ i, f a i = A := by
  obtain ⟨i, hi⟩ := enum_spec a ⟨A, hA⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Bound on all elements used up to stage `i`. -/
noncomputable def U (a b : ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (i+1)).sup fun j => (f a j).sup id) + (b - a) * (i + 1) + 1

lemma U_step (a b i : ℕ) : U a b i + (b - a) ≤ U a b (i+1) := by
  unfold U
  have h1 : ((Finset.range (i+1)).sup fun j => (f a j).sup id) ≤
      ((Finset.range (i+1+1)).sup fun j => (f a j).sup id) :=
    Finset.sup_mono (Finset.range_mono (by omega))
  have h2 : (b - a) * (i + 1 + 1) = (b - a) * (i + 1) + (b - a) := by ring
  rw [h2]
  generalize (b - a) * (i + 1) = c
  omega

lemma U_le_succ (a b i : ℕ) : U a b i ≤ U a b (i+1) :=
  le_trans (Nat.le_add_right _ _) (U_step a b i)

lemma U_mono (a b : ℕ) {i j : ℕ} (h : i ≤ j) : U a b i ≤ U a b j := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (U_le_succ a b _)

lemma f_lt_U (a b : ℕ) (j i : ℕ) (hji : j ≤ i) {x : ℕ} (hx : x ∈ f a j) : x < U a b i := by
  unfold U
  have h1 : x ≤ (f a j).sup id := Finset.le_sup (f := id) hx
  have h2 : (f a j).sup id ≤ ((Finset.range (i+1)).sup fun k => (f a k).sup id) :=
    Finset.le_sup (f := fun k => (f a k).sup id) (by simpa using hji)
  omega

/-- The `b - a` fresh elements added at stage `i`. -/
noncomputable def fresh (a b : ℕ) (i : ℕ) : Finset ℕ :=
  (Finset.range (b - a)).image (fun k => U a b i + 1 + k)

lemma fresh_card (a b i : ℕ) : (fresh a b i).card = b - a := by
  unfold fresh
  rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
  simp

lemma fresh_gt (a b i : ℕ) {x : ℕ} (hx : x ∈ fresh a b i) : U a b i < x := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  omega

lemma fresh_le (a b i : ℕ) {x : ℕ} (hx : x ∈ fresh a b i) : x ≤ U a b i + (b - a) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  simp only [Finset.mem_range] at hk
  omega

/-- Accumulated blocks. -/
noncomputable def G (a b : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => ∅
  | i+1 => if h : ∃ Y ∈ G a b i, f a i ⊆ Y then G a b i
            else insert (f a i ∪ fresh a b i) (G a b i)

lemma G_succ (a b i : ℕ) :
    G a b (i+1) = if h : ∃ Y ∈ G a b i, f a i ⊆ Y then G a b i
      else insert (f a i ∪ fresh a b i) (G a b i) := rfl

lemma G_mono (a b : ℕ) (i : ℕ) : G a b i ⊆ G a b (i+1) := by
  rw [G_succ]
  split
  · exact Finset.Subset.refl _
  · exact Finset.subset_insert _ _

lemma G_subset (a b : ℕ) {i j : ℕ} (h : i ≤ j) : G a b i ⊆ G a b j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact Finset.Subset.trans ih (G_mono a b _)

lemma G_bound (a b : ℕ) : ∀ i Y, Y ∈ G a b i → ∀ x ∈ Y, x ≤ U a b i := by
  intro i
  induction i with
  | zero => intro Y hY; simp [G] at hY
  | succ i ih =>
      intro Y hY x hx
      rw [G_succ] at hY
      split at hY
      · exact le_trans (ih Y hY x hx) (U_mono a b (by omega))
      · rw [Finset.mem_insert] at hY
        rcases hY with rfl | hY
        · rw [Finset.mem_union] at hx
          rcases hx with hx | hx
          · exact le_trans (le_of_lt (f_lt_U a b i i le_rfl hx)) (U_mono a b (by omega))
          · exact le_trans (fresh_le a b i hx) (U_step a b i)
        · exact le_trans (ih Y hY x hx) (U_mono a b (by omega))

lemma G_card (a b : ℕ) (hab : a < b) : ∀ i Y, Y ∈ G a b i → Y.card = b := by
  intro i
  induction i with
  | zero => intro Y hY; simp [G] at hY
  | succ i ih =>
      intro Y hY
      rw [G_succ] at hY
      split at hY
      · exact ih Y hY
      · rw [Finset.mem_insert] at hY
        rcases hY with rfl | hY
        · rw [Finset.card_union_of_disjoint]
          · rw [f_card, fresh_card]; omega
          · rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact absurd (f_lt_U a b i i le_rfl hx1) (not_lt_of_ge (le_of_lt (fresh_gt a b i hx2)))
        · exact ih Y hY

lemma G_stage (a b : ℕ) (i : ℕ) (Y : Finset ℕ) (hY : Y ∈ G a b (i+1)) :
    Y ∈ G a b i ∨ ((¬ ∃ Y' ∈ G a b i, f a i ⊆ Y') ∧ Y = f a i ∪ fresh a b i) := by
  rw [G_succ] at hY
  split at hY
  · exact Or.inl hY
  · rename_i h
    rw [Finset.mem_insert] at hY
    rcases hY with rfl | hY
    · exact Or.inr ⟨h, rfl⟩
    · exact Or.inl hY

end Part

open Part

theorem OMA.solution : type_of% @OMA.S_mo_361215.main := by
  intro a b ha hab
  refine ⟨⋃ i, ↑(G a b i), ?_, ?_⟩
  · intro Y hY
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hY
    exact G_card a b hab i Y hi
  · intro A hA
    obtain ⟨i, hi⟩ := f_surj a A hA
    have hY : ∃ Y ∈ G a b (i+1), f a i ⊆ Y := by
      rw [G_succ]
      split
      · next h => exact h
      · exact ⟨f a i ∪ fresh a b i, Finset.mem_insert_self _ _, Finset.subset_union_left⟩
    obtain ⟨Y, hY, hsub⟩ := hY
    have hAY : A ⊆ Y := by rw [← hi]; exact hsub
    refine ⟨Y, ⟨Set.mem_iUnion.mpr ⟨i+1, hY⟩, hAY⟩, ?_⟩
    intro Y' ⟨hY', hsub'⟩
    by_contra hne
    -- minimal stages of Y and Y'
    have stage : ∀ Z : Finset ℕ, Z ∈ ⋃ i, ↑(G a b i) →
        ∃ k, Z ∈ G a b k ∧ ∀ l < k, Z ∉ G a b l := by
      intro Z hZ
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hZ
      have hex : ∃ k, Z ∈ G a b k := ⟨m, hm⟩
      exact ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩
    obtain ⟨k, hk, hkmin⟩ := stage Y (Set.mem_iUnion.mpr ⟨i+1, hY⟩)
    obtain ⟨k', hk', hk'min⟩ := stage Y' hY'
    have hk1 : 1 ≤ k := by
      by_contra h
      push_neg at h
      have hk0 : k = 0 := by omega
      subst hk0
      simp [G] at hk
    have hk'1 : 1 ≤ k' := by
      by_contra h
      push_neg at h
      have hk'0 : k' = 0 := by omega
      subst hk'0
      simp [G] at hk'
    obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
    obtain ⟨k₀', rfl⟩ : ∃ k₀', k' = k₀' + 1 := ⟨k' - 1, by omega⟩
    have hYstage : (¬ ∃ Y'' ∈ G a b k₀, f a k₀ ⊆ Y'') ∧ Y = f a k₀ ∪ fresh a b k₀ := by
      rcases G_stage a b k₀ Y hk with h | h
      · exact absurd h (hkmin k₀ (by omega))
      · exact h
    have hY'stage : (¬ ∃ Y'' ∈ G a b k₀', f a k₀' ⊆ Y'') ∧ Y' = f a k₀' ∪ fresh a b k₀' := by
      rcases G_stage a b k₀' Y' hk' with h | h
      · exact absurd h (hk'min k₀' (by omega))
      · exact h
    have hkk : k₀ ≠ k₀' := by
      intro h
      subst h
      exact hne (hY'stage.2.trans hYstage.2.symm)
    rcases lt_or_gt_of_ne hkk with hlt | hgt
    · -- k₀ < k₀'
      have hYk' : Y ∈ G a b k₀' := G_subset a b (by omega) hk
      have hAsub : A ⊆ f a k₀' := by
        intro x hx
        have hx' : x ∈ Y' := hsub' hx
        rw [hY'stage.2, Finset.mem_union] at hx'
        rcases hx' with hx' | hx'
        · exact hx'
        · exfalso
          have hx1 : x ≤ U a b k₀' := G_bound a b k₀' Y hYk' x (hAY hx)
          exact absurd (fresh_gt a b k₀' hx') (not_lt_of_ge hx1)
      have hAeq : A = f a k₀' :=
        Finset.eq_of_subset_of_card_le hAsub (by rw [hA, f_card])
      have hcond : ∃ Y'' ∈ G a b k₀', f a k₀' ⊆ Y'' := ⟨Y, hYk', by rw [← hAeq]; exact hAY⟩
      exact hY'stage.1 hcond
    · -- k₀' < k₀ : symmetric
      have hY'k : Y' ∈ G a b k₀ := G_subset a b (by omega) hk'
      have hAsub : A ⊆ f a k₀ := by
        intro x hx
        have hx' : x ∈ Y := hAY hx
        rw [hYstage.2, Finset.mem_union] at hx'
        rcases hx' with hx' | hx'
        · exact hx'
        · exfalso
          have hx1 : x ≤ U a b k₀ := G_bound a b k₀ Y' hY'k x (hsub' hx)
          exact absurd (fresh_gt a b k₀ hx') (not_lt_of_ge hx1)
      have hAeq : A = f a k₀ :=
        Finset.eq_of_subset_of_card_le hAsub (by rw [hA, f_card])
      have hcond : ∃ Y'' ∈ G a b k₀, f a k₀ ⊆ Y'' := ⟨Y', hY'k, by rw [← hAeq]; exact hsub'⟩
      exact hYstage.1 hcond
