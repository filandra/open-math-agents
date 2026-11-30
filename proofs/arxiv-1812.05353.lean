import OMAStatements.S_arxiv_1812_05353

open OMA.S_arxiv_1812_05353
open SimpleGraph

set_option maxHeartbeats 800000 in

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_05353.main := by
  intro V _ G _ h
  classical
  obtain ⟨⟨a, b, hab⟩, ⟨c, d, hcd_ne, hcd⟩, htrans⟩ := h
  -- vertex transitivity from the diagonal orbit
  have hvt : ∀ u v : V, ∃ e : G ≃g G, e u = v := by
    intro u v
    obtain ⟨e, h1, _⟩ := htrans u u v v (by simp) (by
      constructor
      · intro h; exact (G.loopless.irrefl u h).elim
      · intro h; exact (G.loopless.irrefl v h).elim)
    exact ⟨e, h1⟩
  -- degree invariance under automorphisms
  have hdeg : ∀ e : G ≃g G, ∀ v : V, G.degree (e v) = G.degree v := by
    intro e v
    have hne : G.neighborFinset (e v) = (G.neighborFinset v).image e := by
      ext w
      simp only [mem_neighborFinset, Finset.mem_image]
      constructor
      · intro h
        refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
        rw [← e.apply_symm_apply w] at h
        rwa [e.map_rel_iff] at h
      · rintro ⟨x, hx, rfl⟩
        rwa [e.map_rel_iff]
    simp only [SimpleGraph.degree, hne, Finset.card_image_of_injective _ e.injective]
  -- common neighbor count invariance
  have hcn : ∀ e : G ≃g G, ∀ u v : V,
      Fintype.card (G.commonNeighbors (e u) (e v)) = Fintype.card (G.commonNeighbors u v) := by
    intro e u v
    have hset : e '' G.commonNeighbors u v = G.commonNeighbors (e u) (e v) := by
      ext w
      simp only [Set.mem_image, mem_commonNeighbors]
      constructor
      · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
        exact ⟨by rwa [e.map_rel_iff], by rwa [e.map_rel_iff]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
        · rw [← e.apply_symm_apply w] at h1
          rwa [e.map_rel_iff] at h1
        · rw [← e.apply_symm_apply w] at h2
          rwa [e.map_rel_iff] at h2
    exact (Fintype.card_congr
      ((Equiv.Set.image e (G.commonNeighbors u v) e.injective).trans (Equiv.setCongr hset))).symm
  -- assemble
  refine ⟨G.degree a, Fintype.card (G.commonNeighbors a b),
    Fintype.card (G.commonNeighbors c d), ?_⟩
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro v
    obtain ⟨e, he⟩ := hvt a v
    rw [← he, hdeg e a]
  · intro v w hvw
    have hvwne : v ≠ w := hvw.ne
    obtain ⟨e, he1, he2⟩ := htrans a b v w (by simp [hab.ne, hvwne]) (by
      constructor
      · intro _; exact hvw
      · intro _; exact hab)
    rw [← he1, ← he2]
    exact hcn e a b
  · intro v w hvwne hvw
    obtain ⟨e, he1, he2⟩ := htrans c d v w (by simp [hcd_ne, hvwne]) (by
      constructor
      · intro h; exact (hcd h).elim
      · intro h; exact (hvw h).elim)
    rw [← he1, ← he2]
    exact hcn e c d
