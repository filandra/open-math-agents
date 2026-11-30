import OMAStatements.S_arxiv_2207_02271

open OMA.S_arxiv_2207_02271
open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_02271.main := by
  intro m
  have part1 : ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      admissible G m → G.edgeSet.ncard ≤ m := by
    intro V _ G h
    obtain ⟨_, hdeg, hmatch⟩ := h
    let M : G.Subgraph := {
      verts := {v | ∃ w, G.Adj v w}
      Adj := G.Adj
      adj_sub := fun h => h
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => G.adj_symm h⟩
    }
    have hM : M.IsMatching := by
      intro v hv
      obtain ⟨w, hw⟩ := hv
      exact ⟨w, hw, fun w' hw' => hdeg v w' w hw' hw⟩
    have hE : M.edgeSet = G.edgeSet := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b => simp [M]
    rw [← hE]
    exact hmatch M hM
  let G' : SimpleGraph (Fin m × Bool) := {
    Adj := fun p q => p.1 = q.1 ∧ p.2 ≠ q.2
    symm := ⟨fun _ _ h => ⟨h.1.symm, fun hh => h.2 hh.symm⟩⟩
    loopless := ⟨fun _ h => h.2 rfl⟩
  }
  have hcard : (G' : SimpleGraph (Fin m × Bool)).edgeSet.ncard = m := by
    have hrange : (G' : SimpleGraph (Fin m × Bool)).edgeSet =
        Set.range (fun i : Fin m => s((i, false), (i, true))) := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b =>
        simp only [mem_edgeSet, Set.mem_range, Sym2.eq_iff]
        constructor
        · rintro ⟨h1, h2⟩
          rcases a with ⟨i, c⟩
          rcases b with ⟨j, d⟩
          subst h1
          refine ⟨i, ?_⟩
          cases c <;> cases d
          · exact absurd rfl h2
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl h2
        · rintro ⟨i, hi⟩
          rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 <;> subst h2 <;>
            exact ⟨rfl, by simp⟩
    rw [hrange, Set.ncard_range_of_injective]
    · simp
    · intro i j h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.fst h1
  have hadm : admissible G' m := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨hcl, hc⟩ := ht
      have hinj : Set.InjOn (fun p : Fin m × Bool => p.2) t := by
        intro a ha b hb hab
        by_contra hne
        exact (hcl ha hb hne).2 hab
      have h1 := Finset.card_image_of_injOn hinj
      have h3 : (t.image (fun p => p.2)).card ≤ (Finset.univ : Finset Bool).card :=
        Finset.card_le_card (Finset.subset_univ _)
      simp only [Finset.card_univ, Fintype.card_bool] at h3
      omega
    · intro v a b ha hb
      have ha' : v.1 = a.1 ∧ v.2 ≠ a.2 := ha
      have hb' : v.1 = b.1 ∧ v.2 ≠ b.2 := hb
      rcases v with ⟨u, c⟩
      rcases a with ⟨i, d⟩
      rcases b with ⟨j, e⟩
      simp only [Prod.fst, Prod.snd] at ha' hb'
      rw [Prod.ext_iff]
      refine ⟨ha'.1.symm.trans hb'.1, ?_⟩
      cases c <;> cases d <;> cases e <;> simp_all
    · intro M hM
      calc M.edgeSet.ncard ≤ (G' : SimpleGraph (Fin m × Bool)).edgeSet.ncard :=
            Set.ncard_le_ncard (Subgraph.edgeSet_subset M)
              (Set.finite_univ.subset (Set.subset_univ _))
        _ = m := hcard
  exact ⟨part1, ⟨G', hadm, hcard⟩⟩
