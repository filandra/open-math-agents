import OMAStatements.S_mo_385740

open OMA.S_mo_385740

theorem OMA.solution : type_of% @OMA.S_mo_385740.main := by
  intro n hn G H hdeck
  obtain ⟨σ, hσfix, hcards⟩ := hdeck
  set u : Fin n := ⟨n - 2, by omega⟩ with hu
  set v : Fin n := ⟨n - 1, by omega⟩ with hv
  have huval : u.val = n - 2 := rfl
  have hvval : v.val = n - 1 := rfl
  have hulab : ¬ u.val < n - 2 := by omega
  have hvlab : ¬ v.val < n - 2 := by omega
  have huv : u ≠ v := by
    intro h; rw [h] at huval; rw [hvval] at huval; omega
  -- every vertex is labeled, u, or v
  have hclass : ∀ x : Fin n, x.val < n - 2 ∨ x = u ∨ x = v := by
    intro x
    by_cases h : x.val < n - 2
    · exact Or.inl h
    · rcases Nat.lt_or_ge x.val (n - 1) with h2 | h2
      · exact Or.inr (Or.inl (Fin.ext (by omega)))
      · exact Or.inr (Or.inr (Fin.ext (by omega)))
  -- σ maps {u,v} into {u,v}
  have hσmem : ∀ x : Fin n, (x = u ∨ x = v) → (σ x = u ∨ σ x = v) := by
    intro x hx
    rcases hclass (σ x) with h | h | h
    · exfalso
      have h1 := hσfix (σ x) h
      have h2 : σ x = x := σ.injective h1
      rcases hx with rfl | rfl
      · rw [h2] at h; exact hulab h
      · rw [h2] at h; exact hvlab h
    · exact Or.inl h
    · exact Or.inr h
  -- card isos map unlabeled vertices to unlabeled vertices
  have unlab_image : ∀ (w x : Fin n) (hne : x ≠ w), (x = u ∨ x = v) →
      (((hcards w).choose) ⟨x, hne⟩).val = u ∨
        (((hcards w).choose) ⟨x, hne⟩).val = v := by
    intro w x hne hx
    set e := (hcards w).choose with he
    have hspec := (hcards w).choose_spec
    set a := (e ⟨x, hne⟩).val with ha
    have haCod : a ≠ σ w := (e ⟨x, hne⟩).property
    rcases hclass a with lab | h | h
    · exfalso
      have haw : a ≠ w := by
        rcases hclass w with wlab | rfl | rfl
        · rw [hσfix w wlab] at haCod; exact haCod
        · intro h; rw [h] at lab; exact hulab lab
        · intro h; rw [h] at lab; exact hvlab lab
      have h1 := hspec ⟨a, haw⟩ lab
      have h2 : e ⟨x, hne⟩ = e ⟨a, haw⟩ := Subtype.ext (by rw [h1])
      have h3 : (⟨x, hne⟩ : {z : Fin n // z ≠ w}) = ⟨a, haw⟩ := e.injective h2
      have hxa : x = a := congrArg Subtype.val h3
      rcases hx with rfl | rfl
      · rw [← hxa] at lab; exact hulab lab
      · rw [← hxa] at lab; exact hvlab lab
    · exact Or.inl h
    · exact Or.inr h
  -- for w ∈ {u,v}, the card iso at w agrees with σ on unlabeled x ≠ w
  have keyUnlab : ∀ (w x : Fin n) (hne : x ≠ w), (w = u ∨ w = v) → (x = u ∨ x = v) →
      (((hcards w).choose) ⟨x, hne⟩).val = σ x := by
    intro w x hne hw hx
    have h := unlab_image w x hne hx
    have hσx := hσmem x hx
    have haCod : (((hcards w).choose) ⟨x, hne⟩).val ≠ σ w :=
      ((hcards w).choose ⟨x, hne⟩).property
    have hσxne : σ x ≠ σ w := fun h => hne (σ.injective h)
    have hσw := hσmem w hw
    rcases h with hu' | hv'
    · rcases hσx with hσx | hσx
      · rw [hu', hσx]
      · exfalso; rcases hσw with h | h
        · exact haCod (hu'.trans h.symm)
        · exact hσxne (hσx.trans h.symm)
    · rcases hσx with hσx | hσx
      · exfalso; rcases hσw with h | h
        · exact hσxne (hσx.trans h.symm)
        · exact haCod (hv'.trans h.symm)
      · rw [hv', hσx]
  -- for w ∈ {u,v}, the card iso at w agrees with σ on all x ≠ w
  have key : ∀ (w x : Fin n) (hne : x ≠ w), (w = u ∨ w = v) →
      (((hcards w).choose) ⟨x, hne⟩).val = σ x := by
    intro w x hne hw
    have hspec := (hcards w).choose_spec
    rcases hclass x with lab | hx | hx
    · rw [hspec ⟨x, hne⟩ lab, hσfix x lab]
    · exact keyUnlab w x hne hw (Or.inl hx)
    · exact keyUnlab w x hne hw (Or.inr hx)
  -- adjacency via cards at unlabeled vertices
  have adjKey : ∀ (w a b : Fin n) (ha : a ≠ w) (hb : b ≠ w) (hw : w = u ∨ w = v),
      G.Adj a b ↔ H.Adj (σ a) (σ b) := by
    intro w a b ha hb hw
    set e := (hcards w).choose with he
    have h1 : (deleted G w).Adj ⟨a, ha⟩ ⟨b, hb⟩ ↔ G.Adj a b := SimpleGraph.induce_adj
    have h2 : (deleted H (σ w)).Adj (e ⟨a, ha⟩) (e ⟨b, hb⟩) ↔
        (deleted G w).Adj ⟨a, ha⟩ ⟨b, hb⟩ := e.map_rel_iff
    have h3 : (deleted H (σ w)).Adj (e ⟨a, ha⟩) (e ⟨b, hb⟩) ↔
        H.Adj (e ⟨a, ha⟩).val (e ⟨b, hb⟩).val := SimpleGraph.induce_adj
    rw [← h1, ← h2, h3, key w a ha hw, key w b hb hw]
  -- main: σ is a graph iso
  refine ⟨⟨σ, ?_⟩, fun v hv => hσfix v hv⟩
  intro a b
  by_cases hab : a = b
  · subst hab
    simp
  · by_cases hpair : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · -- the pair {u, v}: use a labeled card
      set w0 : Fin n := ⟨0, by omega⟩ with hw0
      have hw0lab : w0.val < n - 2 := by simp [hw0]; omega
      have hu_ne_w0 : u ≠ w0 := by intro h; rw [h] at huval; simp [hw0] at huval; omega
      have hv_ne_w0 : v ≠ w0 := by intro h; rw [h] at hvval; simp [hw0] at hvval; omega
      set e := (hcards w0).choose with he
      have h1 : (deleted G w0).Adj ⟨u, hu_ne_w0⟩ ⟨v, hv_ne_w0⟩ ↔ G.Adj u v :=
        SimpleGraph.induce_adj
      have h2 : (deleted H (σ w0)).Adj (e ⟨u, hu_ne_w0⟩) (e ⟨v, hv_ne_w0⟩) ↔
          (deleted G w0).Adj ⟨u, hu_ne_w0⟩ ⟨v, hv_ne_w0⟩ := e.map_rel_iff
      have h3 : (deleted H (σ w0)).Adj (e ⟨u, hu_ne_w0⟩) (e ⟨v, hv_ne_w0⟩) ↔
          H.Adj (e ⟨u, hu_ne_w0⟩).val (e ⟨v, hv_ne_w0⟩).val := SimpleGraph.induce_adj
      have eu := unlab_image w0 u hu_ne_w0 (Or.inl rfl)
      have ev := unlab_image w0 v hv_ne_w0 (Or.inr rfl)
      have hdist : (e ⟨u, hu_ne_w0⟩).val ≠ (e ⟨v, hv_ne_w0⟩).val := by
        intro h
        exact huv (congrArg Subtype.val (e.injective (Subtype.ext h)))
      have hperm : H.Adj (e ⟨u, hu_ne_w0⟩).val (e ⟨v, hv_ne_w0⟩).val ↔ H.Adj u v := by
        rcases eu with eu | eu <;> rcases ev with ev | ev
        · exact absurd (eu.trans ev.symm) hdist
        · rw [eu, ev]
        · rw [eu, ev]; exact ⟨fun h => h.symm, fun h => h.symm⟩
        · exact absurd (eu.trans ev.symm) hdist
      have hσperm : H.Adj (σ u) (σ v) ↔ H.Adj u v := by
        rcases hσmem u (Or.inl rfl) with hσu | hσu <;>
          rcases hσmem v (Or.inr rfl) with hσv | hσv
        · exact absurd (hσu.trans hσv.symm) (fun h => huv (σ.injective h))
        · rw [hσu, hσv]
        · rw [hσu, hσv]; exact ⟨fun h => h.symm, fun h => h.symm⟩
        · exact absurd (hσu.trans hσv.symm) (fun h => huv (σ.injective h))
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← h1, ← h2, h3, hperm]
        exact hσperm
      · rw [show G.Adj v u ↔ G.Adj u v from ⟨fun h => h.symm, fun h => h.symm⟩,
          ← h1, ← h2, h3, hperm]
        exact (show H.Adj (σ v) (σ u) ↔ H.Adj (σ u) (σ v) from
          ⟨fun h => h.symm, fun h => h.symm⟩).trans hσperm
    · -- pick w ∈ {u,v} avoiding a and b
      have hpick : ∃ w : Fin n, (w = u ∨ w = v) ∧ w ≠ a ∧ w ≠ b := by
        rcases hclass a with alab | rfl | rfl
        · rcases hclass b with blab | rfl | rfl
          · exact ⟨u, Or.inl rfl, by intro h; rw [← h] at alab; exact hulab alab,
              by intro h; rw [← h] at blab; exact hulab blab⟩
          · exact ⟨v, Or.inr rfl, by intro h; rw [← h] at alab; exact hvlab alab,
              fun h => huv h.symm⟩
          · exact ⟨u, Or.inl rfl, by intro h; rw [← h] at alab; exact hulab alab,
              fun h => huv h⟩
        · by_cases hbv : b = v
          · exfalso; exact hpair (Or.inl ⟨rfl, hbv⟩)
          · exact ⟨v, Or.inr rfl, fun h => huv h.symm, fun h => hbv h.symm⟩
        · by_cases hbu : b = u
          · exfalso; exact hpair (Or.inr ⟨rfl, hbu⟩)
          · exact ⟨u, Or.inl rfl, fun h => huv h, fun h => hbu h.symm⟩
      rcases hpick with ⟨w, hw, hwa, hwb⟩
      exact (adjKey w a b hwa.symm hwb.symm hw).symm
