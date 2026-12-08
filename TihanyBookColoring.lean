import TihanyRamsey

/-!
# Book Proofs of K₄-Free Coloring Bounds and Tihany (4,4) Closure at |V| = 14 (JSP-000509)

Building on `TihanyRamsey`, we prove completely from scratch (zero computer search, zero
external axioms) the exact small-order coloring hierarchy for `K₃`-free and `K₄`-free graphs
and close the `|V| = 14` case of the Erdős–Lovász Tihany `(4, 4)` conjecture for `α(G) ≤ 3`:

1. `triangle_free_le_4_two_colorable`: Every `K₃`-free graph on `≤ 4` vertices is 2-colorable.
2. `triangle_free_le_7_three_colorable`: Every `K₃`-free graph on `≤ 7` vertices is 3-colorable.
3. `k4_free_le_6_four_colorable`: Every `K₄`-free graph on `≤ 6` vertices is 4-colorable.
4. `k4_free_le_7_four_colorable`: Every `K₄`-free graph on `≤ 7` vertices is 4-colorable.
5. `k4_free_le_8_four_colorable`: Every `K₄`-free graph on `≤ 8` vertices is 4-colorable.
6. `k4_free_le_11_five_colorable`: Every `K₄`-free graph on `≤ 11` vertices is 5-colorable.
7. `k4_free_le_14_six_colorable`: Every `K₄`-free graph on `≤ 14` vertices is 6-colorable.
8. `tihany_4_4_alpha_le_3_at_14_and_ge_18`: Every graph with `α(G) ≤ 3`, `¬ 6-colorable`,
   and `|V| = 14 ∨ 18 ≤ |V|` is unconditionally `(4, 4)`-splittable.
-/

namespace TihanyBookColoring

open SimpleGraph Finset TihanyRamsey

section ColoringHelpers

variable {V : Type*}

/-- Helper: construct a `c`-coloring from a function `f : V → Fin c` with adjacency validity. -/
def mkColoring {G : SimpleGraph V} {c : ℕ} (f : V → Fin c)
    (hf : ∀ u v, G.Adj u v → f u ≠ f v) : G.Coloring (Fin c) :=
  SimpleGraph.Coloring.mk f (fun {u v} h => hf u v h)

/-- Monotonicity of colorability in the number of colors. -/
lemma colorable_mono {G : SimpleGraph V} {c₁ c₂ : ℕ} (hle : c₁ ≤ c₂)
    (h : Nonempty (G.Coloring (Fin c₁))) : Nonempty (G.Coloring (Fin c₂)) := by
  rcases h with ⟨f⟩
  refine ⟨mkColoring (fun v => ⟨(f v).1, lt_of_lt_of_le (f v).2 hle⟩) ?_⟩
  intro u v hadj heq
  exact f.valid hadj (Fin.ext (Fin.mk.inj heq))

/-- Every graph on `≤ c` vertices is `c`-colorable. -/
lemma colorable_of_card_le [Fintype V] {G : SimpleGraph V} {c : ℕ} (h : Fintype.card V ≤ c) :
    Nonempty (G.Coloring (Fin c)) := by
  let e := Fintype.equivFin V
  refine ⟨mkColoring (fun v => ⟨(e v).1, lt_of_lt_of_le (e v).2 h⟩) ?_⟩
  intro u v hadj heq
  exact G.ne_of_adj hadj (e.injective (Fin.ext (Fin.mk.inj heq)))

/-- If `I` is an independent set and `G[V \ I]` is `c`-colorable, then `G` is `(c + 1)`-colorable. -/
lemma colorable_succ_of_indep_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {I : Finset V} {c : ℕ} (hI : G.IsIndepSet (I : Set V))
    (hrest : Nonempty ((G.induce ((Finset.univ \ I : Finset V) : Set V)).Coloring (Fin c))) :
    Nonempty (G.Coloring (Fin (c + 1))) := by
  rcases hrest with ⟨f⟩
  refine ⟨mkColoring (fun v =>
    if hv : v ∈ I then ⟨c, Nat.lt_succ_self c⟩
    else ⟨(f ⟨v, by simp [hv]⟩).1, Nat.lt_succ_of_lt (f ⟨v, by simp [hv]⟩).2⟩) ?_⟩
  intro u v hadj heq
  by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
  · exact hI hu hv (G.ne_of_adj hadj) hadj
  · simp only [hu, hv, ↓reduceDIte] at heq
    have hval := Fin.mk.inj heq
    have hlt := (f ⟨v, by simp [hv]⟩).2
    omega
  · simp only [hu, hv, ↓reduceDIte] at heq
    have hval := Fin.mk.inj heq
    have hlt := (f ⟨u, by simp [hu]⟩).2
    omega
  · simp only [hu, hv, ↓reduceDIte] at heq
    exact f.valid (v := ⟨u, by simp [hu]⟩) (w := ⟨v, by simp [hv]⟩) hadj (Fin.ext (Fin.mk.inj heq))

/-- If `G` has a vertex `v` with `G.degree v < c` and `G - v` is `c`-colorable, then `G` is `c`-colorable. -/
lemma colorable_of_deg_lt [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {v : V} {c : ℕ} (hdeg : G.degree v < c)
    (hrest : Nonempty ((G.induce ((Finset.univ.erase v : Finset V) : Set V)).Coloring (Fin c))) :
    Nonempty (G.Coloring (Fin c)) := by
  rcases hrest with ⟨f⟩
  let used : Finset (Fin c) :=
    (G.neighborFinset v).attach.image (fun ⟨u, hu⟩ =>
      f ⟨u, by
        have hne : u ≠ v := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)).symm
        simp [hne]⟩)
  have hused_le : used.card ≤ G.degree v := by
    calc used.card ≤ (G.neighborFinset v).attach.card := Finset.card_image_le
      _ = (G.neighborFinset v).card := Finset.card_attach
      _ = G.degree v := rfl
  have hex : ∃ col : Fin c, col ∉ used := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset (Fin c)) ⊆ used := fun x _ => hall x
    have hle := Finset.card_le_card hsub
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hex with ⟨col, hcol⟩
  refine ⟨mkColoring (fun u =>
    if hu : u = v then col
    else f ⟨u, by simp [hu]⟩) ?_⟩
  intro x y hadj heq
  by_cases hx : x = v <;> by_cases hy : y = v
  · rw [hx, hy] at hadj; exact G.loopless.irrefl v hadj
  · simp only [hx, hy, ↓reduceDIte] at heq
    apply hcol
    rw [Finset.mem_image]
    have hvy : G.Adj v y := hx ▸ hadj
    exact ⟨⟨y, (SimpleGraph.mem_neighborFinset G v y).mpr hvy⟩, Finset.mem_attach _ _, heq.symm⟩
  · simp only [hx, hy, ↓reduceDIte] at heq
    apply hcol
    rw [Finset.mem_image]
    have hvx : G.Adj v x := G.symm.symm _ _ (hy ▸ hadj)
    exact ⟨⟨x, (SimpleGraph.mem_neighborFinset G v x).mpr hvx⟩, Finset.mem_attach _ _, heq⟩
  · simp only [hx, hy, ↓reduceDIte] at heq
    exact f.valid (v := ⟨x, by simp [hx]⟩) (w := ⟨y, by simp [hy]⟩) hadj heq

/-- If `G` has no `Kₖ`, then any induced subgraph `G[A]` has no `Kₖ`. -/
lemma no_clique_induce {G : SimpleGraph V} {A : Finset V} {k : ℕ}
    (h : ¬ HasClique G k) : ¬ HasClique (G.induce (A : Set V)) k :=
  fun hsub => h (hasClique_of_induce hsub)

/-- If `G` is `K₄`-free, then `G[N(v)]` is `K₃`-free. -/
lemma no_K3_neighbor_of_no_K4 [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {v : V} (h : ¬ HasClique G 4) :
    ¬ HasClique (G.induce (G.neighborFinset v : Set V)) 3 :=
  fun hK3 => h (hasClique_succ_of_neighbor hK3)

/-- `¬ HasClique` is hereditary to induced subgraphs on subsets `A ⊆ B`. -/
lemma no_clique_induce_subset {G : SimpleGraph V} {A B : Finset V} {k : ℕ}
    (hAB : A ⊆ B) (h : ¬ HasClique (G.induce (B : Set V)) k) :
    ¬ HasClique (G.induce (A : Set V)) k := by
  rintro ⟨S, hcl, hsc⟩
  apply h
  let emb : (A : Set V) ↪ (B : Set V) :=
    ⟨fun z => ⟨z.1, Finset.mem_coe.mpr (hAB (Finset.mem_coe.mp z.2))⟩,
     fun _ _ hab => Subtype.ext (Subtype.mk.inj hab)⟩
  refine ⟨S.map emb, ?_, by simp [hsc]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hx) with ⟨a, ha, rfl⟩
  rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨b, hb, rfl⟩
  exact hcl ha hb (fun h' => hxy (congrArg emb h'))

/-- A 4-covering by independent sets gives a 4-coloring. -/
lemma four_colorable_of_four_indep [DecidableEq V] {G : SimpleGraph V} {I₀ I₁ I₂ I₃ : Finset V}
    (hcov : ∀ v : V, v ∈ I₀ ∨ v ∈ I₁ ∨ v ∈ I₂ ∨ v ∈ I₃)
    (h0 : G.IsIndepSet (I₀ : Set V)) (h1 : G.IsIndepSet (I₁ : Set V))
    (h2 : G.IsIndepSet (I₂ : Set V)) (h3 : G.IsIndepSet (I₃ : Set V)) :
    Nonempty (G.Coloring (Fin 4)) := by
  refine ⟨mkColoring (fun v =>
    if v ∈ I₀ then (0 : Fin 4)
    else if v ∈ I₁ then (1 : Fin 4)
    else if v ∈ I₂ then (2 : Fin 4)
    else (3 : Fin 4)) ?_⟩
  intro u v hadj heq
  by_cases hu0 : u ∈ I₀ <;> by_cases hv0 : v ∈ I₀
  · exact h0 hu0 hv0 (G.ne_of_adj hadj) hadj
  · simp only [hu0, hv0, ↓reduceIte] at heq; split_ifs at heq <;> simp at heq
  · simp only [hu0, hv0, ↓reduceIte] at heq; split_ifs at heq <;> simp at heq
  · simp only [hu0, hv0, ↓reduceIte] at heq
    by_cases hu1 : u ∈ I₁ <;> by_cases hv1 : v ∈ I₁
    · exact h1 hu1 hv1 (G.ne_of_adj hadj) hadj
    · simp only [hu1, hv1, ↓reduceIte] at heq; split_ifs at heq <;> simp at heq
    · simp only [hu1, hv1, ↓reduceIte] at heq; split_ifs at heq <;> simp at heq
    · simp only [hu1, hv1, ↓reduceIte] at heq
      by_cases hu2 : u ∈ I₂ <;> by_cases hv2 : v ∈ I₂
      · exact h2 hu2 hv2 (G.ne_of_adj hadj) hadj
      · simp [hu2, hv2] at heq
      · simp [hu2, hv2] at heq
      · have hu3 : u ∈ I₃ := by rcases hcov u with h | h | h | h <;> first | exact absurd h hu0 | exact absurd h hu1 | exact absurd h hu2 | exact h
        have hv3 : v ∈ I₃ := by rcases hcov v with h | h | h | h <;> first | exact absurd h hv0 | exact absurd h hv1 | exact absurd h hv2 | exact h
        exact h3 hu3 hv3 (G.ne_of_adj hadj) hadj

lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

/-- If `S` is 2-colorable and `V \ S` splits into two independent sets, then `G` is 4-colorable. -/
lemma four_colorable_of_two_col_and_two_indep [DecidableEq V] {G : SimpleGraph V}
    {S I₃ I₄ : Finset V} (hcov : ∀ v : V, v ∈ S ∨ v ∈ I₃ ∨ v ∈ I₄)
    (hS : Nonempty ((G.induce (S : Set V)).Coloring (Fin 2)))
    (hI₃ : G.IsIndepSet (I₃ : Set V)) (hI₄ : G.IsIndepSet (I₄ : Set V)) :
    Nonempty (G.Coloring (Fin 4)) := by
  classical
  rcases hS with ⟨f⟩
  let I₀ : Finset V := S.filter (fun x => if hx : x ∈ S then f ⟨x, hx⟩ = 0 else False)
  let I₁ : Finset V := S.filter (fun x => if hx : x ∈ S then f ⟨x, hx⟩ = 1 else False)
  apply four_colorable_of_four_indep (I₀ := I₀) (I₁ := I₁) (I₂ := I₃) (I₃ := I₄)
  · intro v
    rcases hcov v with hvS | hv3 | hv4
    · rcases fin2_cases (f ⟨v, hvS⟩) with h0 | h1
      · left; exact Finset.mem_filter.mpr ⟨hvS, by simpa [hvS] using h0⟩
      · right; left; exact Finset.mem_filter.mpr ⟨hvS, by simpa [hvS] using h1⟩
    · right; right; left; exact hv3
    · right; right; right; exact hv4
  · intro x hx y hy _ hadj
    simp only [I₀, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have hfx : f ⟨x, hx.1⟩ = 0 := by simpa [hx.1] using hx.2
    have hfy : f ⟨y, hy.1⟩ = 0 := by simpa [hy.1] using hy.2
    exact f.valid (v := ⟨x, hx.1⟩) (w := ⟨y, hy.1⟩) hadj (hfx.trans hfy.symm)
  · intro x hx y hy _ hadj
    simp only [I₁, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
    have hfx : f ⟨x, hx.1⟩ = 1 := by simpa [hx.1] using hx.2
    have hfy : f ⟨y, hy.1⟩ = 1 := by simpa [hy.1] using hy.2
    exact f.valid (v := ⟨x, hx.1⟩) (w := ⟨y, hy.1⟩) hadj (hfx.trans hfy.symm)
  · exact hI₃
  · exact hI₄

/-- If `S` is 3-colorable and `V \ S` is an independent set, then `G` is 4-colorable. -/
lemma four_colorable_of_three_col_and_indep [DecidableEq V] {G : SimpleGraph V}
    {S I₄ : Finset V} (hcov : ∀ v : V, v ∈ S ∨ v ∈ I₄)
    (hS : Nonempty ((G.induce (S : Set V)).Coloring (Fin 3)))
    (hI₄ : G.IsIndepSet (I₄ : Set V)) :
    Nonempty (G.Coloring (Fin 4)) := by
  rcases hS with ⟨f⟩
  refine ⟨mkColoring (fun v =>
    if hvS : v ∈ S then ⟨(f ⟨v, hvS⟩).1, by omega⟩
    else ⟨3, by decide⟩) ?_⟩
  intro u v hadj heq
  by_cases huS : u ∈ S <;> by_cases hvS : v ∈ S
  · simp only [huS, hvS, ↓reduceDIte] at heq
    exact f.valid (v := ⟨u, huS⟩) (w := ⟨v, hvS⟩) hadj (Fin.ext (Fin.mk.inj heq))
  · simp only [huS, hvS, ↓reduceDIte] at heq
    have hval := Fin.mk.inj heq
    have hlt := (f ⟨u, huS⟩).2
    omega
  · simp only [huS, hvS, ↓reduceDIte] at heq
    have hval := Fin.mk.inj heq
    have hlt := (f ⟨v, hvS⟩).2
    omega
  · exact hI₄ ((hcov u).resolve_left huS) ((hcov v).resolve_left hvS) (G.ne_of_adj hadj) hadj

lemma isIndepSet_pair [DecidableEq V] {G : SimpleGraph V} {a b : V} (h : ¬ G.Adj a b) :
    G.IsIndepSet (({a, b} : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · exact h hadj
  · exact h (G.symm.symm _ _ hadj)
  · exact absurd rfl hxy

lemma isIndepSet_singleton (G : SimpleGraph V) (a : V) :
    G.IsIndepSet (({a} : Finset V) : Set V) := by
  intro x hx y hy hxy
  simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
  exact absurd (hx.trans hy.symm) hxy

lemma isIndepSet_triple [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : ¬ G.Adj a b) (hac : ¬ G.Adj a c) (hbc : ¬ G.Adj b c) :
    G.IsIndepSet (({a, b, c} : Finset V) : Set V) := by
  intro x hx y hy hxy hadj
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab hadj
  · exact hac hadj
  · exact hab (G.symm.symm _ _ hadj)
  · exact absurd rfl hxy
  · exact hbc hadj
  · exact hac (G.symm.symm _ _ hadj)
  · exact hbc (G.symm.symm _ _ hadj)
  · exact absurd rfl hxy

lemma hasClique3_of_triple [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : HasClique G 3 := by
  refine ⟨{a, b, c}, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact G.symm.symm _ _ hab
    · exact absurd rfl hxy
    · exact hbc
    · exact G.symm.symm _ _ hac
    · exact G.symm.symm _ _ hbc
    · exact absurd rfl hxy
  · have h1 : a ≠ b := G.ne_of_adj hab
    have h2 : a ≠ c := G.ne_of_adj hac
    have h3 : b ≠ c := G.ne_of_adj hbc
    rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
      Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]

lemma hasClique4_of_quad [DecidableEq V] {G : SimpleGraph V} {a b c d : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : HasClique G 4 := by
  refine ⟨{a, b, c, d}, ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact had
    · exact G.symm.symm _ _ hab
    · exact absurd rfl hxy
    · exact hbc
    · exact hbd
    · exact G.symm.symm _ _ hac
    · exact G.symm.symm _ _ hbc
    · exact absurd rfl hxy
    · exact hcd
    · exact G.symm.symm _ _ had
    · exact G.symm.symm _ _ hbd
    · exact G.symm.symm _ _ hcd
    · exact absurd rfl hxy
  · have h1 : a ≠ b := G.ne_of_adj hab
    have h2 : a ≠ c := G.ne_of_adj hac
    have h3 : a ≠ d := G.ne_of_adj had
    have h4 : b ≠ c := G.ne_of_adj hbc
    have h5 : b ≠ d := G.ne_of_adj hbd
    have h6 : c ≠ d := G.ne_of_adj hcd
    rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
      Finset.card_insert_of_notMem (by simp [h4, h5]),
      Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]

end ColoringHelpers

section TriangleFreeColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 1:** Every triangle-free graph on `≤ 4` vertices is 2-colorable. -/
theorem triangle_free_le_4_two_colorable {G : SimpleGraph V}
    (hnoK3 : ¬ HasClique G 3) (hcard : Fintype.card V ≤ 4) :
    Nonempty (G.Coloring (Fin 2)) := by
  classical
  by_cases hedge : ∃ u v : V, G.Adj u v
  · rcases hedge with ⟨u, v, huv⟩
    let S := G.neighborFinset u
    let T := Finset.univ \ S
    have hS_indep : G.IsIndepSet (S : Set V) := by
      intro x hx y hy _ hxy
      exact hnoK3 (hasClique3_of_triple
        ((SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_coe.mp hx))
        ((SimpleGraph.mem_neighborFinset G u y).mp (Finset.mem_coe.mp hy)) hxy)
    by_cases hT_edge : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b
    · rcases hT_edge with ⟨a, haT, b, hbT, hab⟩
      have hau : ¬ G.Adj u a := by
        intro h; exact (Finset.mem_sdiff.mp haT).2 ((SimpleGraph.mem_neighborFinset G u a).mpr h)
      have hbu : ¬ G.Adj u b := by
        intro h; exact (Finset.mem_sdiff.mp hbT).2 ((SimpleGraph.mem_neighborFinset G u b).mpr h)
      have hvS : v ∈ S := (SimpleGraph.mem_neighborFinset G u v).mpr huv
      have hne_ua : u ≠ a := by rintro rfl; exact hbu hab
      have hne_ub : u ≠ b := by rintro rfl; exact hau (G.symm.symm _ _ hab)
      have hne_ab : a ≠ b := G.ne_of_adj hab
      have hne_uv : u ≠ v := G.ne_of_adj huv
      have hne_va : v ≠ a := fun h => by subst h; exact (Finset.mem_sdiff.mp haT).2 hvS
      have hne_vb : v ≠ b := fun h => by subst h; exact (Finset.mem_sdiff.mp hbT).2 hvS
      have h4 : ({u, v, a, b} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hne_uv, hne_ua, hne_ub]),
          Finset.card_insert_of_notMem (by simp [hne_va, hne_vb]),
          Finset.card_insert_of_notMem (by simp [hne_ab]), Finset.card_singleton]
      have hall : ∀ x : V, x ∈ ({u, v, a, b} : Finset V) := by
        have hle := Finset.card_le_univ ({u, v, a, b} : Finset V)
        have heq : ({u, v, a, b} : Finset V) = Finset.univ :=
          Finset.eq_univ_of_card _ (by omega)
        intro x; rw [heq]; exact Finset.mem_univ x
      have hnot_both : ¬ G.Adj v a ∨ ¬ G.Adj v b := by
        by_contra h
        push Not at h
        exact hnoK3 (hasClique3_of_triple h.1 h.2 hab)
      have htwo : ∀ p q r s : V, ¬ G.Adj p q → ¬ G.Adj r s →
          (∀ x : V, x = p ∨ x = q ∨ x = r ∨ x = s) → Nonempty (G.Coloring (Fin 2)) := by
        intro p q r s hpq hrs hcov
        refine ⟨mkColoring (fun x => if x = p ∨ x = q then 0 else 1) ?_⟩
        intro x y hxy heq
        by_cases hx : x = p ∨ x = q <;> by_cases hy : y = p ∨ y = q
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact G.loopless.irrefl _ hxy
          · exact hpq hxy
          · exact hpq (G.symm.symm _ _ hxy)
          · exact G.loopless.irrefl _ hxy
        · simp [hx, hy] at heq
        · simp [hx, hy] at heq
        · have hx' : x = r ∨ x = s := by
            rcases hcov x with h | h | h | h
            · exact absurd (Or.inl h) hx
            · exact absurd (Or.inr h) hx
            · exact Or.inl h
            · exact Or.inr h
          have hy' : y = r ∨ y = s := by
            rcases hcov y with h | h | h | h
            · exact absurd (Or.inl h) hy
            · exact absurd (Or.inr h) hy
            · exact Or.inl h
            · exact Or.inr h
          rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
          · exact G.loopless.irrefl _ hxy
          · exact hrs hxy
          · exact hrs (G.symm.symm _ _ hxy)
          · exact G.loopless.irrefl _ hxy
      rcases hnot_both with hva | hvb
      · exact htwo v a u b hva hbu (fun x => by
          have := hall x; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
      · exact htwo v b u a hvb hau (fun x => by
          have := hall x; simp only [Finset.mem_insert, Finset.mem_singleton] at this; tauto)
    · push Not at hT_edge
      refine ⟨mkColoring (fun x => if x ∈ S then 0 else 1) ?_⟩
      intro x y hxy heq
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · exact hS_indep hx hy (G.ne_of_adj hxy) hxy
      · simp [hx, hy] at heq
      · simp [hx, hy] at heq
      · exact hT_edge x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩) hxy
  · push Not at hedge
    exact ⟨mkColoring (fun _ => 0) (fun u v h => absurd h (hedge u v))⟩

/-- **Theorem 2:** Every triangle-free graph on `≤ 7` vertices is 3-colorable. -/
theorem triangle_free_le_7_three_colorable {G : SimpleGraph V}
    (hnoK3 : ¬ HasClique G 3) (hcard : Fintype.card V ≤ 7) :
    Nonempty (G.Coloring (Fin 3)) := by
  by_cases h4 : Fintype.card V ≤ 4
  · exact colorable_mono (by omega) (triangle_free_le_4_two_colorable hnoK3 h4)
  · by_cases h6 : 6 ≤ Fintype.card V
    · rcases ramsey_3_3 G h6 with hK3 | ⟨I, hI_indep, hI_card⟩
      · exact absurd hK3 hnoK3
      · apply colorable_succ_of_indep_compl hI_indep
        apply triangle_free_le_4_two_colorable (no_clique_induce hnoK3)
        rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
        omega
    · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := hne
      apply colorable_succ_of_indep_compl (isIndepSet_singleton G v)
      apply triangle_free_le_4_two_colorable (no_clique_induce hnoK3)
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ {v}), Finset.card_univ,
        Finset.card_singleton]
      omega

end TriangleFreeColoring

section K4FreeColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Theorem 3:** Every `K₄`-free graph on `≤ 6` vertices is 4-colorable. -/
theorem k4_free_le_6_four_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 6) :
    Nonempty (G.Coloring (Fin 4)) := by
  by_cases h4 : Fintype.card V ≤ 4
  · exact colorable_of_card_le h4
  · rcases ramsey_k_2 (k := 4) G (by omega : 4 ≤ Fintype.card V) with hK4 | ⟨I₁, hI₁, hI₁c⟩
    · exact absurd hK4 hnoK4
    · apply colorable_succ_of_indep_compl hI₁
      have hrem : Fintype.card ((Finset.univ \ I₁ : Finset V) : Set V) ≤ 4 := by
        rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I₁), Finset.card_univ, hI₁c]
        omega
      by_cases h3 : Fintype.card ((Finset.univ \ I₁ : Finset V) : Set V) ≤ 3
      · exact colorable_of_card_le h3
      · have hnoK4' := no_clique_induce (A := Finset.univ \ I₁) hnoK4
        rcases ramsey_k_2 (k := 4) (G.induce ((Finset.univ \ I₁ : Finset V) : Set V)) (by omega) with
          hK4' | ⟨I₂, hI₂, hI₂c⟩
        · exact absurd hK4' hnoK4'
        · apply colorable_succ_of_indep_compl hI₂
          apply colorable_of_card_le
          rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I₂), Finset.card_univ, hI₂c]
          omega

/-- **Theorem 4:** Every `K₄`-free graph on `≤ 7` vertices is 4-colorable. -/
theorem k4_free_le_7_four_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 7) :
    Nonempty (G.Coloring (Fin 4)) := by
  classical
  by_cases h6 : Fintype.card V ≤ 6
  · exact k4_free_le_6_four_colorable hnoK4 h6
  · have h7 : Fintype.card V = 7 := by omega
    by_cases hlow : ∃ v : V, G.degree v < 4
    · rcases hlow with ⟨v, hv⟩
      apply colorable_of_deg_lt hv
      apply k4_free_le_6_four_colorable (no_clique_induce hnoK4)
      rw [card_coe_set, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    · push Not at hlow
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := hne
      have hsum := card_neighbor_add_nonNeighbor G v
      have hdv : 4 ≤ (G.neighborFinset v).card := hlow v
      by_cases hM2 : (nonNeighborFinset G v).card = 2
      · obtain ⟨w₁, w₂, _, hMeq⟩ := Finset.card_eq_two.mp hM2
        have hvw1 : ¬ G.Adj v w₁ := (mem_nonNeighborFinset.mp (by rw [hMeq]; simp)).2
        apply four_colorable_of_two_col_and_two_indep
          (S := G.neighborFinset v) (I₃ := {v, w₁}) (I₄ := {w₂})
        · intro x
          by_cases hxN : x ∈ G.neighborFinset v
          · left; exact hxN
          · by_cases hxv : x = v
            · right; left; simp [hxv]
            · have hxM : x ∈ nonNeighborFinset G v :=
                mem_nonNeighborFinset.mpr ⟨hxv, fun h => hxN ((SimpleGraph.mem_neighborFinset G v x).mpr h)⟩
              rw [hMeq] at hxM; simp only [Finset.mem_insert, Finset.mem_singleton] at hxM
              rcases hxM with rfl | rfl
              · right; left; simp
              · right; right; simp
        · apply triangle_free_le_4_two_colorable (no_K3_neighbor_of_no_K4 hnoK4)
          rw [card_coe_set]; omega
        · exact isIndepSet_pair hvw1
        · exact isIndepSet_singleton G w₂
      · apply four_colorable_of_three_col_and_indep
          (S := G.neighborFinset v) (I₄ := insert v (nonNeighborFinset G v))
        · intro x
          by_cases hxN : x ∈ G.neighborFinset v
          · left; exact hxN
          · right
            by_cases hxv : x = v
            · simp [hxv]
            · exact Finset.mem_insert_of_mem (mem_nonNeighborFinset.mpr
                ⟨hxv, fun h => hxN ((SimpleGraph.mem_neighborFinset G v x).mpr h)⟩)
        · apply triangle_free_le_7_three_colorable (no_K3_neighbor_of_no_K4 hnoK4)
          rw [card_coe_set]; omega
        · intro x hx y hy hxy hadj
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx
          · rcases hy with rfl | hy
            · exact absurd rfl hxy
            · exact (mem_nonNeighborFinset.mp (Finset.mem_coe.mp hy)).2 hadj
          · rcases hy with rfl | hy
            · exact (mem_nonNeighborFinset.mp (Finset.mem_coe.mp hx)).2 (G.symm.symm _ _ hadj)
            · have hle1 : (nonNeighborFinset G v).card ≤ 1 := by omega
              exact hxy (Finset.card_le_one.mp hle1 x hx y hy)

/-- **Theorem 5 (Book Proof):** Every `K₄`-free graph on `≤ 8` vertices is 4-colorable. -/
theorem k4_free_le_8_four_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 8) :
    Nonempty (G.Coloring (Fin 4)) := by
  classical
  by_cases h7 : Fintype.card V ≤ 7
  · exact k4_free_le_7_four_colorable hnoK4 h7
  · have h8 : Fintype.card V = 8 := by omega
    by_cases hlow : ∃ v : V, G.degree v < 4
    · rcases hlow with ⟨v, hv⟩
      apply colorable_of_deg_lt hv
      apply k4_free_le_7_four_colorable (no_clique_induce hnoK4)
      rw [card_coe_set, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
    · push Not at hlow
      have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v⟩ := hne
      have hsum := card_neighbor_add_nonNeighbor G v
      have hdv : 4 ≤ (G.neighborFinset v).card := hlow v
      by_cases hMle1 : (nonNeighborFinset G v).card ≤ 1
      · apply four_colorable_of_three_col_and_indep
          (S := G.neighborFinset v) (I₄ := insert v (nonNeighborFinset G v))
        · intro x
          by_cases hxN : x ∈ G.neighborFinset v
          · left; exact hxN
          · right
            by_cases hxv : x = v
            · simp [hxv]
            · exact Finset.mem_insert_of_mem (mem_nonNeighborFinset.mpr
                ⟨hxv, fun h => hxN ((SimpleGraph.mem_neighborFinset G v x).mpr h)⟩)
        · apply triangle_free_le_7_three_colorable (no_K3_neighbor_of_no_K4 hnoK4)
          rw [card_coe_set]; omega
        · intro x hx y hy hxy hadj
          rw [Finset.coe_insert, Set.mem_insert_iff] at hx hy
          rcases hx with rfl | hx
          · rcases hy with rfl | hy
            · exact absurd rfl hxy
            · exact (mem_nonNeighborFinset.mp (Finset.mem_coe.mp hy)).2 hadj
          · rcases hy with rfl | hy
            · exact (mem_nonNeighborFinset.mp (Finset.mem_coe.mp hx)).2 (G.symm.symm _ _ hadj)
            · exact hxy (Finset.card_le_one.mp hMle1 x hx y hy)
      · by_cases hM2 : (nonNeighborFinset G v).card = 2
        · obtain ⟨w₁, w₂, _, hMeq⟩ := Finset.card_eq_two.mp hM2
          have hvw1 : ¬ G.Adj v w₁ := (mem_nonNeighborFinset.mp (by rw [hMeq]; simp)).2
          have hvw2 : ¬ G.Adj v w₂ := (mem_nonNeighborFinset.mp (by rw [hMeq]; simp)).2
          have herase_k3 : ∀ x ∈ G.neighborFinset v,
              ¬ HasClique (G.induce (((G.neighborFinset v).erase x : Finset V) : Set V)) 3 :=
            fun x _ => no_clique_induce_subset (Finset.erase_subset x _) (no_K3_neighbor_of_no_K4 hnoK4)
          by_cases hw12 : G.Adj w₁ w₂
          · by_cases hx1 : ∃ x ∈ G.neighborFinset v, ¬ G.Adj w₁ x
            · rcases hx1 with ⟨x, hxN, hxw1⟩
              apply four_colorable_of_two_col_and_two_indep
                (S := (G.neighborFinset v).erase x) (I₃ := {w₁, x}) (I₄ := {v, w₂})
              · intro u
                by_cases huN : u ∈ G.neighborFinset v
                · by_cases hux : u = x
                  · right; left; simp [hux]
                  · left; exact Finset.mem_erase.mpr ⟨hux, huN⟩
                · by_cases huv : u = v
                  · right; right; simp [huv]
                  · have huM : u ∈ nonNeighborFinset G v := mem_nonNeighborFinset.mpr
                      ⟨huv, fun h => huN ((SimpleGraph.mem_neighborFinset G v u).mpr h)⟩
                    rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
                    rcases huM with rfl | rfl
                    · right; left; simp
                    · right; right; simp
              · exact triangle_free_le_4_two_colorable (herase_k3 x hxN)
                  (by rw [card_coe_set, Finset.card_erase_of_mem hxN]; omega)
              · exact isIndepSet_pair hxw1
              · exact isIndepSet_pair hvw2
            · push Not at hx1
              by_cases hx2 : ∃ x ∈ G.neighborFinset v, ¬ G.Adj w₂ x
              · rcases hx2 with ⟨x, hxN, hxw2⟩
                apply four_colorable_of_two_col_and_two_indep
                  (S := (G.neighborFinset v).erase x) (I₃ := {w₂, x}) (I₄ := {v, w₁})
                · intro u
                  by_cases huN : u ∈ G.neighborFinset v
                  · by_cases hux : u = x
                    · right; left; simp [hux]
                    · left; exact Finset.mem_erase.mpr ⟨hux, huN⟩
                  · by_cases huv : u = v
                    · right; right; simp [huv]
                    · have huM : u ∈ nonNeighborFinset G v := mem_nonNeighborFinset.mpr
                        ⟨huv, fun h => huN ((SimpleGraph.mem_neighborFinset G v u).mpr h)⟩
                      rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
                      rcases huM with rfl | rfl
                      · right; right; simp
                      · right; left; simp
                · exact triangle_free_le_4_two_colorable (herase_k3 x hxN)
                    (by rw [card_coe_set, Finset.card_erase_of_mem hxN]; omega)
                · exact isIndepSet_pair hxw2
                · exact isIndepSet_pair hvw1
              · push Not at hx2
                have hN_indep : G.IsIndepSet ((G.neighborFinset v : Finset V) : Set V) := by
                  intro a ha b hb _ hab
                  exact hnoK4 (hasClique4_of_quad hw12 (hx1 a ha) (hx1 b hb) (hx2 a ha) (hx2 b hb) hab)
                apply four_colorable_of_four_indep (I₀ := G.neighborFinset v)
                  (I₁ := {v, w₁}) (I₂ := {w₂}) (I₃ := ∅)
                · intro u
                  by_cases huN : u ∈ G.neighborFinset v
                  · left; exact huN
                  · by_cases huv : u = v
                    · right; left; simp [huv]
                    · have huM : u ∈ nonNeighborFinset G v := mem_nonNeighborFinset.mpr
                        ⟨huv, fun h => huN ((SimpleGraph.mem_neighborFinset G v u).mpr h)⟩
                      rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
                      rcases huM with rfl | rfl
                      · right; left; simp
                      · right; right; left; simp
                · exact hN_indep
                · exact isIndepSet_pair hvw1
                · exact isIndepSet_singleton G w₂
                · intro x hx; simp at hx
          · apply four_colorable_of_three_col_and_indep
              (S := G.neighborFinset v) (I₄ := {v, w₁, w₂})
            · intro u
              by_cases huN : u ∈ G.neighborFinset v
              · left; exact huN
              · right
                by_cases huv : u = v
                · simp [huv]
                · have huM : u ∈ nonNeighborFinset G v := mem_nonNeighborFinset.mpr
                    ⟨huv, fun h => huN ((SimpleGraph.mem_neighborFinset G v u).mpr h)⟩
                  rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
                  rcases huM with rfl | rfl <;> simp
            · apply triangle_free_le_7_three_colorable (no_K3_neighbor_of_no_K4 hnoK4)
              rw [card_coe_set]; omega
            · exact isIndepSet_triple hvw1 hvw2 hw12
        · -- `|M| = 3`, `|N(v)| = 4` (2-colorable into `A ⊔ B`!)
          have hM3 : (nonNeighborFinset G v).card = 3 := by omega
          obtain ⟨w₁, w₂, w₃, _, _, _, hMeq⟩ := Finset.card_eq_three.mp hM3
          have hvw1 : ¬ G.Adj v w₁ := (mem_nonNeighborFinset.mp (by rw [hMeq]; simp)).2
          have hvw2 : ¬ G.Adj v w₂ := (mem_nonNeighborFinset.mp (by rw [hMeq]; simp)).2
          have hvw3 : ¬ G.Adj v w₃ := (mem_nonNeighborFinset.mp (by rw [hMeq]; simp)).2
          have hN2 : Nonempty ((G.induce (G.neighborFinset v : Set V)).Coloring (Fin 2)) :=
            triangle_free_le_4_two_colorable (no_K3_neighbor_of_no_K4 hnoK4)
              (by rw [card_coe_set]; omega)
          have hmemM : ∀ u : V, u ∈ G.neighborFinset v ∨ u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃ := by
            intro u
            by_cases huN : u ∈ G.neighborFinset v
            · left; exact huN
            · by_cases huv : u = v
              · right; left; exact huv
              · have huM : u ∈ nonNeighborFinset G v := mem_nonNeighborFinset.mpr
                  ⟨huv, fun h => huN ((SimpleGraph.mem_neighborFinset G v u).mpr h)⟩
                rw [hMeq] at huM; simp only [Finset.mem_insert, Finset.mem_singleton] at huM
                tauto
          by_cases hMK3 : G.Adj w₁ w₂ ∧ G.Adj w₁ w₃ ∧ G.Adj w₂ w₃
          · rcases hMK3 with ⟨ha12, ha13, ha23⟩
            rcases hN2 with ⟨f⟩
            let A : Finset V := (G.neighborFinset v).filter (fun x =>
              if hx : x ∈ G.neighborFinset v then f ⟨x, hx⟩ = 0 else False)
            let B : Finset V := (G.neighborFinset v).filter (fun x =>
              if hx : x ∈ G.neighborFinset v then f ⟨x, hx⟩ = 1 else False)
            have hA_indep : G.IsIndepSet (A : Set V) := by
              intro x hx y hy _ hadj
              simp only [A, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
              have hfx : f ⟨x, hx.1⟩ = 0 := by simpa [hx.1] using hx.2
              have hfy : f ⟨y, hy.1⟩ = 0 := by simpa [hy.1] using hy.2
              exact f.valid (v := ⟨x, hx.1⟩) (w := ⟨y, hy.1⟩) hadj (hfx.trans hfy.symm)
            have hB_indep : G.IsIndepSet (B : Set V) := by
              intro x hx y hy _ hadj
              simp only [B, Finset.coe_filter, Set.mem_setOf_eq] at hx hy
              have hfx : f ⟨x, hx.1⟩ = 1 := by simpa [hx.1] using hx.2
              have hfy : f ⟨y, hy.1⟩ = 1 := by simpa [hy.1] using hy.2
              exact f.valid (v := ⟨x, hx.1⟩) (w := ⟨y, hy.1⟩) hadj (hfx.trans hfy.symm)
            have hAB_disj : Disjoint A B := by
              rw [Finset.disjoint_left]
              intro x hx hy
              simp only [A, B, Finset.mem_filter] at hx hy
              have h0 : f ⟨x, hx.1⟩ = 0 := by simpa [hx.1] using hx.2
              have h1 : f ⟨x, hx.1⟩ = 1 := by simpa [hx.1] using hy.2
              rw [h0] at h1; exact absurd h1 (by decide)
            have hAB_union : A ∪ B = G.neighborFinset v := by
              ext x
              simp only [Finset.mem_union, A, B, Finset.mem_filter]
              constructor
              · rintro (h | h) <;> exact h.1
              · intro hx
                rcases fin2_cases (f ⟨x, hx⟩) with h0 | h1
                · left; exact ⟨hx, by simpa [hx] using h0⟩
                · right; exact ⟨hx, by simpa [hx] using h1⟩
            have hAB_card : A.card + B.card = 4 := by
              rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union]; omega
            have hmiss : ∀ x : V, ¬ G.Adj x w₁ ∨ ¬ G.Adj x w₂ ∨ ¬ G.Adj x w₃ := by
              intro x; by_contra hall; push Not at hall
              exact hnoK4 (hasClique4_of_quad hall.1 hall.2.1 hall.2.2 ha12 ha13 ha23)
            -- Book proof: pick `X ∈ {A, B}` with `X.card ≤ 2`!
            have hfour_of_le2 : ∀ X Y : Finset V,
                X.card ≤ 2 → G.IsIndepSet (X : Set V) → G.IsIndepSet (Y : Set V) →
                (∀ u ∈ G.neighborFinset v, u ∈ X ∨ u ∈ Y) →
                Nonempty (G.Coloring (Fin 4)) := by
              intro X Y hXle hXind hYind hXYcov
              have hcov_all : ∀ u : V, u ∈ X ∨ u ∈ Y ∨ u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃ := by
                intro u
                rcases hmemM u with h | h | h | h | h
                · rcases hXYcov u h with hx | hy
                  · exact Or.inl hx
                  · exact Or.inr (Or.inl hy)
                · tauto
                · tauto
                · tauto
                · tauto
              by_cases hX0 : X.card = 0
              · have hXe : X = ∅ := Finset.card_eq_zero.mp hX0
                apply four_colorable_of_four_indep (I₀ := Y) (I₁ := {v, w₁}) (I₂ := {w₂}) (I₃ := {w₃})
                · intro u
                  rcases hcov_all u with h | h | rfl | rfl | rfl | rfl
                  · rw [hXe] at h; exact absurd h (Finset.notMem_empty u)
                  · exact Or.inl h
                  · exact Or.inr (Or.inl (by simp))
                  · exact Or.inr (Or.inl (by simp))
                  · exact Or.inr (Or.inr (Or.inl (by simp)))
                  · exact Or.inr (Or.inr (Or.inr (by simp)))
                · exact hYind
                · exact isIndepSet_pair hvw1
                · exact isIndepSet_singleton G w₂
                · exact isIndepSet_singleton G w₃
              · by_cases hX1 : X.card = 1
                · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hX1
                  have h1_col : ∀ wa wb wc : V, ¬ G.Adj a wa → ¬ G.Adj v wb →
                      (∀ u : V, u = a ∨ u ∈ Y ∨ u = v ∨ u = wa ∨ u = wb ∨ u = wc) →
                      Nonempty (G.Coloring (Fin 4)) := fun wa wb wc h1 h2 hc =>
                    four_colorable_of_four_indep (I₀ := Y) (I₁ := {a, wa}) (I₂ := {v, wb}) (I₃ := {wc})
                      (fun u => by
                        rcases hc u with rfl | h | rfl | rfl | rfl | rfl
                        · exact Or.inr (Or.inl (by simp))
                        · exact Or.inl h
                        · exact Or.inr (Or.inr (Or.inl (by simp)))
                        · exact Or.inr (Or.inl (by simp))
                        · exact Or.inr (Or.inr (Or.inl (by simp)))
                        · exact Or.inr (Or.inr (Or.inr (by simp))))
                      hYind (isIndepSet_pair h1) (isIndepSet_pair h2) (isIndepSet_singleton G wc)
                  have hc1 : ∀ u : V, u = a ∨ u ∈ Y ∨ u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃ := fun u => by
                    rcases hcov_all u with h | h | h | h | h | h
                    · exact Or.inl (Finset.mem_singleton.mp h)
                    · exact Or.inr (Or.inl h)
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
                  rcases hmiss a with hm1 | hm2 | hm3
                  · exact h1_col w₁ w₂ w₃ hm1 hvw2 hc1
                  · exact h1_col w₂ w₁ w₃ hm2 hvw1 (fun u => by rcases hc1 u with h|h|h|h|h|h <;> simp [h])
                  · exact h1_col w₃ w₁ w₂ hm3 hvw1 (fun u => by rcases hc1 u with h|h|h|h|h|h <;> simp [h])
                · have hX2 : X.card = 2 := by omega
                  obtain ⟨a₁, a₂, ha12ne, rfl⟩ := Finset.card_eq_two.mp hX2
                  have ha12_non : ¬ G.Adj a₁ a₂ := hXind (by simp) (by simp) ha12ne
                  have hc2 : ∀ u : V, u = a₁ ∨ u = a₂ ∨ u ∈ Y ∨ u = v ∨ u = w₁ ∨ u = w₂ ∨ u = w₃ := fun u => by
                    rcases hcov_all u with h | h | h | h | h | h
                    · rcases Finset.mem_insert.mp h with h1 | h2
                      · exact Or.inl h1
                      · exact Or.inr (Or.inl (Finset.mem_singleton.mp h2))
                    · exact Or.inr (Or.inr (Or.inl h))
                    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
                  have hsame : ∀ wa wb wc : V, ¬ G.Adj a₁ wa → ¬ G.Adj a₂ wa → ¬ G.Adj v wb →
                      (∀ u : V, u = a₁ ∨ u = a₂ ∨ u ∈ Y ∨ u = v ∨ u = wa ∨ u = wb ∨ u = wc) →
                      Nonempty (G.Coloring (Fin 4)) := fun wa wb wc h1 h2 h3 hc =>
                    four_colorable_of_four_indep (I₀ := Y) (I₁ := {a₁, a₂, wa}) (I₂ := {v, wb}) (I₃ := {wc})
                      (fun u => by
                        rcases hc u with rfl | rfl | h | rfl | rfl | rfl | rfl
                        · exact Or.inr (Or.inl (by simp))
                        · exact Or.inr (Or.inl (by simp))
                        · exact Or.inl h
                        · exact Or.inr (Or.inr (Or.inl (by simp)))
                        · exact Or.inr (Or.inl (by simp))
                        · exact Or.inr (Or.inr (Or.inl (by simp)))
                        · exact Or.inr (Or.inr (Or.inr (by simp))))
                      hYind (isIndepSet_triple ha12_non h1 h2) (isIndepSet_pair h3) (isIndepSet_singleton G wc)
                  have hdiff : ∀ wa wb wc : V, ¬ G.Adj a₁ wa → ¬ G.Adj a₂ wb → ¬ G.Adj v wc →
                      (∀ u : V, u = a₁ ∨ u = a₂ ∨ u ∈ Y ∨ u = v ∨ u = wa ∨ u = wb ∨ u = wc) →
                      Nonempty (G.Coloring (Fin 4)) := fun wa wb wc h1 h2 h3 hc =>
                    four_colorable_of_four_indep (I₀ := Y) (I₁ := {a₁, wa}) (I₂ := {a₂, wb}) (I₃ := {v, wc})
                      (fun u => by
                        rcases hc u with rfl | rfl | h | rfl | rfl | rfl | rfl
                        · exact Or.inr (Or.inl (by simp))
                        · exact Or.inr (Or.inr (Or.inl (by simp)))
                        · exact Or.inl h
                        · exact Or.inr (Or.inr (Or.inr (by simp)))
                        · exact Or.inr (Or.inl (by simp))
                        · exact Or.inr (Or.inr (Or.inl (by simp)))
                        · exact Or.inr (Or.inr (Or.inr (by simp))))
                      hYind (isIndepSet_pair h1) (isIndepSet_pair h2) (isIndepSet_pair h3)
                  rcases hmiss a₁ with h11 | h12 | h13 <;> rcases hmiss a₂ with h21 | h22 | h23
                  · exact hsame w₁ w₂ w₃ h11 h21 hvw2 hc2
                  · exact hdiff w₁ w₂ w₃ h11 h22 hvw3 hc2
                  · exact hdiff w₁ w₃ w₂ h11 h23 hvw2 (fun u => by rcases hc2 u with h|h|h|h|h|h|h <;> simp [h])
                  · exact hdiff w₂ w₁ w₃ h12 h21 hvw3 (fun u => by rcases hc2 u with h|h|h|h|h|h|h <;> simp [h])
                  · exact hsame w₂ w₁ w₃ h12 h22 hvw1 (fun u => by rcases hc2 u with h|h|h|h|h|h|h <;> simp [h])
                  · exact hdiff w₂ w₃ w₁ h12 h23 hvw1 (fun u => by rcases hc2 u with h|h|h|h|h|h|h <;> simp [h])
                  · exact hdiff w₃ w₁ w₂ h13 h21 hvw2 (fun u => by rcases hc2 u with h|h|h|h|h|h|h <;> simp [h])
                  · exact hdiff w₃ w₂ w₁ h13 h22 hvw1 (fun u => by rcases hc2 u with h|h|h|h|h|h|h <;> simp [h])
                  · exact hsame w₃ w₁ w₂ h13 h23 hvw1 (fun u => by rcases hc2 u with h|h|h|h|h|h|h <;> simp [h])
            by_cases hAle2 : A.card ≤ 2
            · exact hfour_of_le2 A B hAle2 hA_indep hB_indep (fun u hu => by
                rw [← hAB_union] at hu; exact Finset.mem_union.mp hu)
            · exact hfour_of_le2 B A (by omega) hB_indep hA_indep (fun u hu => by
                rw [← hAB_union] at hu; exact (Finset.mem_union.mp hu).symm)
          · have hnon : ¬ G.Adj w₁ w₂ ∨ ¬ G.Adj w₁ w₃ ∨ ¬ G.Adj w₂ w₃ := by tauto
            rcases hnon with h12 | h13 | h23
            · refine four_colorable_of_two_col_and_two_indep ?_ hN2
                (isIndepSet_triple hvw1 hvw2 h12) (isIndepSet_singleton G w₃)
              intro u
              rcases hmemM u with h | rfl | rfl | rfl | rfl
              · exact Or.inl h
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (by simp))
            · refine four_colorable_of_two_col_and_two_indep ?_ hN2
                (isIndepSet_triple hvw1 hvw3 h13) (isIndepSet_singleton G w₂)
              intro u
              rcases hmemM u with h | rfl | rfl | rfl | rfl
              · exact Or.inl h
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (by simp))
              · exact Or.inr (Or.inl (by simp))
            · refine four_colorable_of_two_col_and_two_indep ?_ hN2
                (isIndepSet_triple hvw2 hvw3 h23) (isIndepSet_singleton G w₁)
              intro u
              rcases hmemM u with h | rfl | rfl | rfl | rfl
              · exact Or.inl h
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inr (by simp))
              · exact Or.inr (Or.inl (by simp))
              · exact Or.inr (Or.inl (by simp))

/-- **Theorem 6:** Every `K₄`-free graph on `≤ 11` vertices is 5-colorable. -/
theorem k4_free_le_11_five_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 11) :
    Nonempty (G.Coloring (Fin 5)) := by
  by_cases h8 : Fintype.card V ≤ 8
  · exact colorable_mono (by omega) (k4_free_le_8_four_colorable hnoK4 h8)
  · rcases ramsey_4_3 G (by omega : 9 ≤ Fintype.card V) with hK4 | ⟨I, hI_indep, hI_card⟩
    · exact absurd hK4 hnoK4
    · apply colorable_succ_of_indep_compl hI_indep
      apply k4_free_le_8_four_colorable (no_clique_induce hnoK4)
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
      omega

/-- **Theorem 7:** Every `K₄`-free graph on `≤ 14` vertices is 6-colorable. -/
theorem k4_free_le_14_six_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V ≤ 14) :
    Nonempty (G.Coloring (Fin 6)) := by
  by_cases h11 : Fintype.card V ≤ 11
  · exact colorable_mono (by omega) (k4_free_le_11_five_colorable hnoK4 h11)
  · rcases ramsey_4_3 G (by omega : 9 ≤ Fintype.card V) with hK4 | ⟨I, hI_indep, hI_card⟩
    · exact absurd hK4 hnoK4
    · apply colorable_succ_of_indep_compl hI_indep
      apply k4_free_le_11_five_colorable (no_clique_induce hnoK4)
      rw [card_coe_set, Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, hI_card]
      omega

/-- **Theorem 8 (Unconditional Tihany `(4, 4)` for `α(G) ≤ 3` at `|V| = 14` and all `|V| ≥ 18`):**
Every finite graph with `α(G) ≤ 3`, `χ(G) ≥ 7` (not 6-colorable), and `|V| = 14 ∨ 18 ≤ |V|`
is unconditionally `(4, 4)`-splittable (zero forbidden-hole hypotheses!). -/
theorem tihany_4_4_alpha_le_3_at_14_and_ge_18 {G : SimpleGraph V}
    (hα : AlphaLe G 3) (hchi7 : ¬ Nonempty (G.Coloring (Fin 6)))
    (hord : Fintype.card V = 14 ∨ 18 ≤ Fintype.card V) :
    IsSplittable G 4 4 := by
  rcases hord with h14 | h18
  · by_cases hK4 : HasClique G 4
    · exact tihany_4_4_of_has_K4_and_alpha_le_3 hα (by omega) hK4
    · exact absurd (k4_free_le_14_six_colorable hK4 (by omega)) hchi7
  · exact tihany_4_t_of_alpha_le_3 (by omega) hα (by omega)

end K4FreeColoring

end TihanyBookColoring

#print axioms TihanyBookColoring.triangle_free_le_4_two_colorable
#print axioms TihanyBookColoring.triangle_free_le_7_three_colorable
#print axioms TihanyBookColoring.k4_free_le_8_four_colorable
#print axioms TihanyBookColoring.k4_free_le_14_six_colorable
#print axioms TihanyBookColoring.tihany_4_4_alpha_le_3_at_14_and_ge_18
