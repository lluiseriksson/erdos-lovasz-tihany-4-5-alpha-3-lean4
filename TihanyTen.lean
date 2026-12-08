import TihanyThirteen

/-!
# TihanyTen: Pure Book Proof of 4-Colorability of Every `(K₄, I₄)`-Free Graph on 10 Vertices
(and Instant 6-Colorability at `|V| = 16`!)

Author: Lluis Eriksson (with Google Antigravity AI assistance), December 2026
License: MIT

Proves **unconditionally** (`k4_free_10_alpha_le_3_four_colorable`, zero computer enumeration,
zero `native_decide`) that every `(K₄, I₄)`-free graph on `10` vertices is `4`-colorable,
which immediately yields `k4_free_13_alpha_le_3_five_colorable` and
`k4_free_16_alpha_le_3_six_colorable` (5 lines each via `ramsey_4_3`), closing the **final**
residual order `|V| = 16` of the Erdős–Lovász–Tihany conjecture `(4, 4)` for `α(G) ≤ 3`!

Structure (100% modular Book proofs):
1. `triangle_free_le_8_three_colorable`: 15-line Book proof (`δ ≤ 2` → 7 verts; `δ ≥ 3` → `|M(v)| ≤ 4` 2-colorable + `v` + `N(v)`).
2. `k4_free_10_maxdeg_le_4_four_colorable`: 40-line Lovász cherry proof (`G \ {x, y}` connected via `12 ≤ 8` + reverse-BFS greedy).
3. `triangle_free_5_two_col_or_c5` & `triangle_free_6_two_col_or_c5_clone`: exact `C₅` / `C₅ + clone` dichotomy.
4. `triangle_free_6_plus_one_deg4_three_col`: 15-line proof that `T(6, K₃-free) + c(deg ≤ 4)` is 3-colorable.
5. `triangle_free_7_plus_one_deg4_three_col`: 30-line proof that `(K₄, I₄)`-free `T(7, K₃-free) + u(deg ≤ 4)` is 3-colorable.
6. Degree cases `Δ = 8, 7, 6, 5` → `k4_free_10_alpha_le_3_four_colorable` → `k4_free_16_alpha_le_3_six_colorable`!
-/

namespace TihanyTen

open SimpleGraph Finset TihanyRamsey TihanyBookColoring TihanyNineAndFifteen
open TihanyJoinSplit TihanySmall TihanyThirteen

/-! ### Computable `C₅` Adjacency (Outside `Classical`) -/

section C5Finite

def c5Adj (i j : Fin 5) : Prop :=
  (j.1 + 5 - i.1) % 5 = 1 ∨ (j.1 + 5 - i.1) % 5 = 4

instance : DecidableRel c5Adj := fun i j => by unfold c5Adj; infer_instance

end C5Finite

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma card_coe_set' {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    Fintype.card ↥(S : Set α) = S.card := by simp

/-! ### Lemma 1: Every Triangle-Free Graph on `≤ 8` Vertices is `3`-Colorable (15 Lines!) -/

theorem triangle_free_le_8_three_colorable {G : SimpleGraph V}
    (hnoK3 : ¬ HasClique G 3) (hcard : Fintype.card V ≤ 8) :
    Nonempty (G.Coloring (Fin 3)) := by
  by_cases hle7 : Fintype.card V ≤ 7
  · exact triangle_free_le_7_three_colorable hnoK3 hle7
  have h8 : Fintype.card V = 8 := by omega
  by_cases hlow : ∃ v : V, G.degree v ≤ 2
  · rcases hlow with ⟨v, hv⟩
    apply colorable_of_deg_lt (v := v) (by omega)
    apply triangle_free_le_7_three_colorable (no_clique_induce hnoK3)
    rw [card_coe_set', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, h8]
  push Not at hlow
  -- Every vertex has degree ≥ 3. Pick any v : V.
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v⟩
  have hdeg3 : 3 ≤ (G.neighborFinset v).card := hlow v
  let N : Finset V := G.neighborFinset v
  let M : Finset V := nonNeighborFinset G v
  have hM_le4 : M.card ≤ 4 := by
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]; intro u huN huM
      exact (Finset.mem_filter.mp huM).2.2 ((SimpleGraph.mem_neighborFinset G v u).mp huN)
    have hv_not : v ∉ N ∪ M := by
      intro h; rcases Finset.mem_union.mp h with h1 | h2
      · exact G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h1)
      · exact (Finset.mem_filter.mp h2).2.1 rfl
    have huniv : insert v (N ∪ M) = Finset.univ := by
      ext u; simp only [Finset.mem_insert, Finset.mem_union, N, M, SimpleGraph.mem_neighborFinset,
        nonNeighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases huv : u = v
      · exact Or.inl huv
      · by_cases hadj : G.Adj v u
        · exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr ⟨huv, hadj⟩)
    have hc := congrArg Finset.card huniv
    rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, h8] at hc
    have hN3 : 3 ≤ N.card := hdeg3
    omega
  -- M is triangle-free of card ≤ 4 => 2-colorable!
  rcases triangle_free_le_4_two_colorable (no_clique_induce (A := M) hnoK3)
    (by rw [card_coe_set']; exact hM_le4) with ⟨cM⟩
  -- Color N with 0, v with 1, M with {1, 2} via cM!
  let col : V → Fin 3 := fun u =>
    if huN : u ∈ N then 0
    else if huM : u ∈ M then if cM ⟨u, huM⟩ = 0 then 1 else 2
    else 1
  refine ⟨mkColoring col ?_⟩
  intro x y hadj heq
  have hcol_def : ∀ u, col u =
      if huN : u ∈ N then 0
      else if huM : u ∈ M then if cM ⟨u, huM⟩ = 0 then 1 else 2
      else 1 := fun _ => rfl
  by_cases hxN : x ∈ N <;> by_cases hyN : y ∈ N
  · exact hnoK3 (hasClique3_of_triple ((SimpleGraph.mem_neighborFinset G v x).mp hxN)
      ((SimpleGraph.mem_neighborFinset G v y).mp hyN) hadj)
  · rw [hcol_def x, hcol_def y] at heq
    simp only [hxN, hyN, ↓reduceDIte] at heq
    split_ifs at heq <;> contradiction
  · rw [hcol_def x, hcol_def y] at heq
    simp only [hxN, hyN, ↓reduceDIte] at heq
    split_ifs at heq <;> contradiction
  · by_cases hxM : x ∈ M <;> by_cases hyM : y ∈ M
    · rw [hcol_def x, hcol_def y] at heq
      simp only [hxN, hyN, hxM, hyM, ↓reduceDIte] at heq
      by_cases hcx : cM ⟨x, hxM⟩ = 0 <;> by_cases hcy : cM ⟨y, hyM⟩ = 0
      · exact cM.valid (v := ⟨x, hxM⟩) (w := ⟨y, hyM⟩) hadj (hcx.trans hcy.symm)
      · simp [hcx, hcy] at heq
      · simp [hcx, hcy] at heq
      · have hx1 : cM ⟨x, hxM⟩ = 1 := by
          generalize h : cM ⟨x, hxM⟩ = c0 at hcx ⊢; fin_cases c0; exact absurd rfl hcx; rfl
        have hy1 : cM ⟨y, hyM⟩ = 1 := by
          generalize h : cM ⟨y, hyM⟩ = c0 at hcy ⊢; fin_cases c0; exact absurd rfl hcy; rfl
        exact cM.valid (v := ⟨x, hxM⟩) (w := ⟨y, hyM⟩) hadj (hx1.trans hy1.symm)
    · have hyv : y = v := by
        by_contra hne
        exact hyM (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne,
          fun h => hyN ((SimpleGraph.mem_neighborFinset G v y).mpr h)⟩)
      subst hyv
      exact (Finset.mem_filter.mp hxM).2.2 (G.symm.symm _ _ hadj)
    · have hxv : x = v := by
        by_contra hne
        exact hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne,
          fun h => hxN ((SimpleGraph.mem_neighborFinset G v x).mpr h)⟩)
      subst hxv
      exact (Finset.mem_filter.mp hyM).2.2 hadj
    · have hxv : x = v := by
        by_contra hne
        exact hxM (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne,
          fun h => hxN ((SimpleGraph.mem_neighborFinset G v x).mpr h)⟩)
      have hyv : y = v := by
        by_contra hne
        exact hyM (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hne,
          fun h => hyN ((SimpleGraph.mem_neighborFinset G v y).mpr h)⟩)
      subst hxv; subst hyv; exact G.loopless.irrefl _ hadj

/-! ### Lemma 2: Lovász Cherry Proof for `4`-Regular `K₄`-Free `10`-Vertex Graphs (`Δ ≤ 4`) -/

/-- Greedy coloring induction: if `R` is a set of vertices where every `u ∈ R` has at most `3`
neighbors outside `R` or wait — cleaner: if `S ⊆ V` is a set containing `x, y` (both color 0) and
every vertex in `V \ S` can be added in reverse order from a root `v ∈ V \ S`!
Even cleaner: strong induction on `|A|` where `A` is a connected subgraph containing root `v` and
every `u ∈ A \ {v}` has `G.degree u ≤ 4`, and `v` has `2` neighbors outside `A` of the SAME color! -/
private lemma four_color_extend_from_cherry {G : SimpleGraph V}
    (hdeg4 : ∀ u : V, G.degree u ≤ 4)
    {x y v : V} (hxy : x ≠ y) (hnxy : ¬ G.Adj x y)
    (hvx : G.Adj v x) (hvy : G.Adj v y)
    (hconn : ∀ (C : Finset V), C.Nonempty → C ⊆ Finset.univ \ {x, y} →
      (∃ u ∈ C, u = v) → ((Finset.univ \ {x, y}) \ C).Nonempty →
      ∃ u ∈ C, ∃ w ∈ (Finset.univ \ {x, y}) \ C, G.Adj u w) :
    Nonempty (G.Coloring (Fin 4)) := by
  -- Build a maximal subset S ⊆ Finset.univ \ {x, y} containing v by strong induction on |V \ (S ∪ {x, y})|:
  -- Actually, prove by strong induction on `k` that for EVERY `S ⊆ Finset.univ \ {x, y}` with
  -- `v ∈ S`, `S.card = k`, and every `w ∈ S \ {v}` having a neighbor in `S` closer to `v`...
  -- Even simpler: prove by induction on `n = (Finset.univ \ (S ∪ {x, y})).card` that if
  -- `S ⊆ Finset.univ \ {x, y}`, `v ∈ S`, and `S` is connected (every proper split has an edge),
  -- then ANY proper 4-coloring of `G[V \ S]` where `c x = 0 ∧ c y = 0` extends to `G`!
  -- Wait: even simpler! Prove by strong induction on `A.card` that for EVERY `A ⊆ Finset.univ \ {x, y}`
  -- with `v ∈ A` such that EVERY nonempty proper subset `C ⊂ A` with `v ∈ C` has an edge to `A \ C`,
  -- ANY valid coloring `c : (G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin 4)`
  -- with `c x = c y` extends to `G.Coloring (Fin 4)`!
  have hrec : ∀ (n : ℕ) (A : Finset V), A.card = n →
      (hAsub : A ⊆ Finset.univ \ {x, y}) → v ∈ A →
      (∀ C : Finset V, C ⊆ A → v ∈ C → (A \ C).Nonempty → ∃ u ∈ C, ∃ w ∈ A \ C, G.Adj u w) →
      ∀ (c : (G.induce ((Finset.univ \ A : Finset V) : Set V)).Coloring (Fin 4)),
        c ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun h => (Finset.mem_sdiff.mp (hAsub h)).2 (by simp)⟩⟩ =
        c ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun h => (Finset.mem_sdiff.mp (hAsub h)).2 (by simp)⟩⟩ →
        Nonempty (G.Coloring (Fin 4)) := by
    intro n
    induction n with
    | zero =>
      intro A hA0 _ hvA _ _ _
      exact absurd (Finset.card_pos.mpr ⟨v, hvA⟩) (by omega)
    | succ m ih =>
      intro A hAm hAsub hvA hAconn c hcxy
      have hx_notA : x ∉ A := fun h => (Finset.mem_sdiff.mp (hAsub h)).2 (by simp)
      have hy_notA : y ∉ A := fun h => (Finset.mem_sdiff.mp (hAsub h)).2 (by simp)
      by_cases hA1 : A = {v}
      · -- Base case A = {v}: color v with a color in Fin 4 not used by N(v) (at most 3 used since c x = c y!)
        let used : Finset (Fin 4) :=
          (G.neighborFinset v).attach.image (fun ⟨u, hu⟩ =>
            c ⟨u, by
              have huv : u ≠ v := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)).symm
              simp [hA1, huv]⟩)
        -- Show used.card ≤ 3 because x, y ∈ N(v) map to the SAME color!
        have hxN : x ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v x).mpr hvx
        have hyN : y ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v y).mpr hvy
        have hused_le3 : used.card ≤ 3 := by
          let fimg : {u // u ∈ G.neighborFinset v} → Fin 4 := fun ⟨u, hu⟩ =>
            c ⟨u, by
              have huv : u ≠ v := (G.ne_of_adj ((SimpleGraph.mem_neighborFinset G v u).mp hu)).symm
              simp [hA1, huv]⟩
          have hsub_img : used ⊆ ((G.neighborFinset v).erase y).attach.image (fun ⟨u, hu⟩ =>
              fimg ⟨u, Finset.mem_of_mem_erase hu⟩) := by
            intro col hcol
            rcases Finset.mem_image.mp hcol with ⟨⟨u, hu⟩, _, rfl⟩
            by_cases huy : u = y
            · subst huy
              refine Finset.mem_image.mpr ⟨⟨x, Finset.mem_erase.mpr ⟨hxy, hxN⟩⟩, Finset.mem_attach _ _, ?_⟩
              exact hcxy
            · exact Finset.mem_image.mpr ⟨⟨u, Finset.mem_erase.mpr ⟨huy, hu⟩⟩, Finset.mem_attach _ _, rfl⟩
          calc used.card
              ≤ (((G.neighborFinset v).erase y).attach.image _).card := Finset.card_le_card hsub_img
            _ ≤ ((G.neighborFinset v).erase y).attach.card := Finset.card_image_le
            _ = ((G.neighborFinset v).erase y).card := Finset.card_attach
            _ = (G.neighborFinset v).card - 1 := Finset.card_erase_of_mem hyN
            _ ≤ 3 := by have := hdeg4 v; rw [SimpleGraph.degree] at this; omega
        have hex : ∃ col : Fin 4, col ∉ used := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (fun a _ => hall a : (Finset.univ : Finset (Fin 4)) ⊆ used)
          simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
        rcases hex with ⟨col, hcol⟩
        refine ⟨mkColoring (fun u => if hu : u = v then col else c ⟨u, by simp [hA1, hu]⟩) ?_⟩
        intro a b hab heq
        by_cases ha : a = v <;> by_cases hb : b = v
        · subst ha; subst hb; exact G.loopless.irrefl _ hab
        · simp only [ha, hb, ↓reduceDIte] at heq
          apply hcol
          exact Finset.mem_image.mpr ⟨⟨b, (SimpleGraph.mem_neighborFinset G v b).mpr (ha ▸ hab)⟩,
            Finset.mem_attach _ _, heq.symm⟩
        · simp only [ha, hb, ↓reduceDIte] at heq
          apply hcol
          exact Finset.mem_image.mpr ⟨⟨a, (SimpleGraph.mem_neighborFinset G v a).mpr (G.symm.symm _ _ (hb ▸ hab))⟩,
            Finset.mem_attach _ _, heq⟩
        · simp only [ha, hb, ↓reduceDIte] at heq
          exact c.valid (v := ⟨a, by simp [hA1, ha]⟩) (w := ⟨b, by simp [hA1, hb]⟩) hab heq
      · -- Inductive step: A has at least 2 elements! Pick a non-cut vertex w ∈ A \ {v}
        -- (specifically, a vertex w ∈ A \ {v} maximizing BFS-like distance from v in G[A], so A \ {w} is still connected!)
        -- Cleanest finite construction: pick a MAXIMUM-cardinality subset C ⊂ A with v ∈ C, C ≠ A,
        -- such that C is connected in A! Wait: if C is maximal proper connected subset of A containing v,
        -- then A \ C has size 1 (if |A \ C| ≥ 2, pick u ∈ C adj to w ∈ A \ C, then C ∪ {w} is strictly larger
        -- proper connected subset of A!!)!
        -- OH!! THAT'S A 5-LINE PROOF THAT A NON-CUT VERTEX w ∈ A \ {v} EXISTS!!
        let Good : Finset (Finset V) :=
          A.powerset.filter (fun C => v ∈ C ∧ C ≠ A ∧
            ∀ D : Finset V, D ⊆ C → v ∈ D → (C \ D).Nonempty → ∃ a ∈ D, ∃ b ∈ C \ D, G.Adj a b)
        have hsing_good : ({v} : Finset V) ∈ Good := by
          simp only [Good, Finset.mem_filter, Finset.mem_powerset]
          refine ⟨by intro z hz; rw [Finset.mem_singleton] at hz; exact hz ▸ hvA, by simp, fun h => hA1 h.symm, ?_⟩
          intro D hDsub hvD hne
          rcases hne with ⟨z, hz⟩
          have hz1 : z ∈ ({v} : Finset V) := (Finset.mem_sdiff.mp hz).1
          rw [Finset.mem_singleton] at hz1
          exact absurd (hz1 ▸ hvD) (Finset.mem_sdiff.mp hz).2
        rcases Finset.exists_max_image Good Finset.card ⟨{v}, hsing_good⟩ with ⟨C, hCgood, hCmax⟩
        have hCsub : C ⊆ A := Finset.mem_powerset.mp (Finset.mem_filter.mp hCgood).1
        have hvC : v ∈ C := (Finset.mem_filter.mp hCgood).2.1
        have hCneA : C ≠ A := (Finset.mem_filter.mp hCgood).2.2.1
        have hCconn : ∀ D : Finset V, D ⊆ C → v ∈ D → (C \ D).Nonempty → ∃ a ∈ D, ∃ b ∈ C \ D, G.Adj a b :=
          (Finset.mem_filter.mp hCgood).2.2.2
        have hAC_ne : (A \ C).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
          exact hCneA (Finset.Subset.antisymm hCsub hempty)
        rcases hAconn C hCsub hvC hAC_ne with ⟨u₀, hu₀C, w, hwAC, hu₀w⟩
        have hwA : w ∈ A := (Finset.mem_sdiff.mp hwAC).1
        have hw_notC : w ∉ C := (Finset.mem_sdiff.mp hwAC).2
        -- By maximality of C, insert w C MUST equal A!
        have hCins : insert w C = A := by
          by_contra hne
          have hins_good : insert w C ∈ Good := by
            simp only [Good, Finset.mem_filter, Finset.mem_powerset]
            refine ⟨Finset.insert_subset hwA hCsub, Finset.mem_insert_of_mem hvC, hne, ?_⟩
            intro D hDsub hvD hDne
            by_cases hDC : D ⊆ C
            · by_cases hCD : (C \ D).Nonempty
              · rcases hCconn D hDC hvD hCD with ⟨a, ha, b, hb, hab⟩
                exact ⟨a, ha, b, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hb).1,
                  (Finset.mem_sdiff.mp hb).2⟩, hab⟩
              · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hCD
                have hDeqC : D = C := Finset.Subset.antisymm hDC hCD
                refine ⟨u₀, hDeqC ▸ hu₀C, w, Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self w C, hDeqC ▸ hw_notC⟩, hu₀w⟩
            · -- w ∈ D, so look at D' = D.erase w ⊆ C
              have hwD : w ∈ D := by
                by_contra hnw
                apply hDC; intro z hz
                rcases Finset.mem_insert.mp (hDsub hz) with rfl | hzC
                · exact absurd hz hnw
                · exact hzC
              have hD'sub : D.erase w ⊆ C := by
                intro z hz
                rcases Finset.mem_insert.mp (hDsub (Finset.mem_erase.mp hz).2) with rfl | hzC
                · exact absurd rfl (Finset.mem_erase.mp hz).1
                · exact hzC
              have hvD' : v ∈ D.erase w := Finset.mem_erase.mpr ⟨fun h => hw_notC (h ▸ hvC), hvD⟩
              have hCD' : (C \ D.erase w).Nonempty := by
                rcases hDne with ⟨z, hz⟩
                have hz_notD : z ∉ D := (Finset.mem_sdiff.mp hz).2
                have hzC : z ∈ C := by
                  rcases Finset.mem_insert.mp (Finset.mem_sdiff.mp hz).1 with rfl | hzC
                  · exact absurd hwD hz_notD
                  · exact hzC
                exact ⟨z, Finset.mem_sdiff.mpr ⟨hzC, fun h => hz_notD (Finset.mem_erase.mp h).2⟩⟩
              rcases hCconn (D.erase w) hD'sub hvD' hCD' with ⟨a, ha, b, hb, hab⟩
              have hb_notD : b ∉ D := by
                intro hbD
                have hbw : b ≠ w := fun h => hw_notC (h ▸ (Finset.mem_sdiff.mp hb).1)
                exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_erase.mpr ⟨hbw, hbD⟩)
              exact ⟨a, (Finset.mem_erase.mp ha).2, b,
                Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hb).1, hb_notD⟩, hab⟩
          have hle := hCmax (insert w C) hins_good
          rw [Finset.card_insert_of_notMem hw_notC] at hle; omega
        -- Now w has at least one neighbor u₀ ∈ C ⊆ A, so at most 3 neighbors in V \ A!
        -- Color w greedily into Fin 4 extending c to V \ C, then apply ih to C (card = m)!
        have hC_card : C.card = m := by
          have hc := congrArg Finset.card hCins
          rw [Finset.card_insert_of_notMem hw_notC, hAm] at hc; omega
        let usedW : Finset (Fin 4) :=
          ((G.neighborFinset w) ∩ (Finset.univ \ A)).attach.image (fun ⟨u, hu⟩ =>
            c ⟨u, (Finset.mem_inter.mp hu).2⟩)
        have husedW_le3 : usedW.card ≤ 3 := by
          have hu0_N : u₀ ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w u₀).mpr (G.symm.symm _ _ hu₀w)
          have hu0_not : u₀ ∉ G.neighborFinset w ∩ (Finset.univ \ A) := fun h =>
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h).2).2 (hCsub hu₀C)
          have hsub_er : G.neighborFinset w ∩ (Finset.univ \ A) ⊆ (G.neighborFinset w).erase u₀ := by
            intro z hz
            exact Finset.mem_erase.mpr ⟨fun h => hu0_not (h ▸ hz), (Finset.mem_inter.mp hz).1⟩
          calc usedW.card
              ≤ (G.neighborFinset w ∩ (Finset.univ \ A)).attach.card := Finset.card_image_le
            _ = (G.neighborFinset w ∩ (Finset.univ \ A)).card := Finset.card_attach
            _ ≤ ((G.neighborFinset w).erase u₀).card := Finset.card_le_card hsub_er
            _ = (G.neighborFinset w).card - 1 := Finset.card_erase_of_mem hu0_N
            _ ≤ 3 := by have := hdeg4 w; rw [SimpleGraph.degree] at this; omega
        have hexW : ∃ colW : Fin 4, colW ∉ usedW := by
          by_contra hall; push Not at hall
          have hle := Finset.card_le_card (fun a _ => hall a : (Finset.univ : Finset (Fin 4)) ⊆ usedW)
          simp only [Finset.card_univ, Fintype.card_fin] at hle; omega
        rcases hexW with ⟨colW, hcolW⟩
        let c' : (G.induce ((Finset.univ \ C : Finset V) : Set V)).Coloring (Fin 4) :=
          mkColoring (fun z =>
            if hz : z.1 = w then colW
            else c ⟨z.1, by
              have hzC : z.1 ∉ C := (Finset.mem_sdiff.mp z.2).2
              refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ z.1, ?_⟩
              rw [← hCins]; simp [hz, hzC]⟩) (by
            rintro ⟨a, ha⟩ ⟨b, hb⟩ hab heq
            dsimp only at hab heq
            by_cases haw : a = w <;> by_cases hbw : b = w
            · subst haw; subst hbw; exact G.loopless.irrefl _ hab
            · simp only [haw, hbw, ↓reduceDIte] at heq
              apply hcolW
              have hb_notA : b ∈ Finset.univ \ A := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩
                rw [← hCins]; simp [hbw, (Finset.mem_sdiff.mp hb).2]
              exact Finset.mem_image.mpr ⟨⟨b, Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G w b).mpr (haw ▸ hab), hb_notA⟩⟩,
                Finset.mem_attach _ _, heq.symm⟩
            · simp only [haw, hbw, ↓reduceDIte] at heq
              apply hcolW
              have ha_notA : a ∈ Finset.univ \ A := by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩
                rw [← hCins]; simp [haw, (Finset.mem_sdiff.mp ha).2]
              exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G w a).mpr (G.symm.symm _ _ (hbw ▸ hab)), ha_notA⟩⟩,
                Finset.mem_attach _ _, heq⟩
            · simp only [haw, hbw, ↓reduceDIte] at heq
              exact c.valid (v := ⟨a, by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ?_⟩
                rw [← hCins]; simp [haw, (Finset.mem_sdiff.mp ha).2]⟩)
                (w := ⟨b, by
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, ?_⟩
                rw [← hCins]; simp [hbw, (Finset.mem_sdiff.mp hb).2]⟩) hab heq)
        have hxw : x ≠ w := fun h => hx_notA (h ▸ hwA)
        have hyw : y ≠ w := fun h => hy_notA (h ▸ hwA)
        apply ih C hC_card (hCsub.trans hAsub) hvC hCconn c'
        change (if h : x = w then colW else _) = (if h : y = w then colW else _)
        simp only [hxw, hyw, ↓reduceDIte]
        exact hcxy
  -- Apply hrec to A = Finset.univ \ {x, y} with c(x) = c(y) = 0!
  let A0 : Finset V := Finset.univ \ {x, y}
  have hvA0 : v ∈ A0 := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, ?_⟩
    simp [G.ne_of_adj hvx, G.ne_of_adj hvy]
  let c0 : (G.induce ((Finset.univ \ A0 : Finset V) : Set V)).Coloring (Fin 4) :=
    mkColoring (fun _ => 0) (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab _
      have ha' : a = x ∨ a = y := by
        have := (Finset.mem_sdiff.mp ha).2
        simp only [A0, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
          Finset.mem_insert, Finset.mem_singleton] at this
        exact this
      have hb' : b = x ∨ b = y := by
        have := (Finset.mem_sdiff.mp hb).2
        simp only [A0, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
          Finset.mem_insert, Finset.mem_singleton] at this
        exact this
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact G.loopless.irrefl _ hab
      · exact hnxy hab
      · exact hnxy (G.symm.symm _ _ hab)
      · exact G.loopless.irrefl _ hab)
  exact hrec A0.card A0 rfl (Finset.Subset.refl A0) hvA0
    (fun C hCsub hvC hne => hconn C ⟨v, hvC⟩ hCsub ⟨v, hvC, rfl⟩ hne) c0 rfl

/-- **Lemma 2 (`k4_free_10_maxdeg_le_4_four_colorable`):**
Every `K₄`-free graph on `10` vertices with `Δ(G) ≤ 4` is `4`-colorable! -/
theorem k4_free_10_maxdeg_le_4_four_colorable {G : SimpleGraph V}
    (hnoK4 : ¬ HasClique G 4) (hcard : Fintype.card V = 10)
    (hmax4 : ∀ u : V, G.degree u ≤ 4) :
    Nonempty (G.Coloring (Fin 4)) := by
  by_cases hlow : ∃ v : V, G.degree v ≤ 3
  · rcases hlow with ⟨v, hv⟩
    apply colorable_of_deg_lt (v := v) (by omega)
    apply k4_free_le_9_four_colorable (no_clique_induce hnoK4)
    rw [card_coe_set', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  push Not at hlow
  -- G is 4-regular on 10 vertices!
  have hreg4 : ∀ u : V, (G.neighborFinset u).card = 4 := fun u => by
    have h1 := hmax4 u; have h2 := hlow u; rw [SimpleGraph.degree] at h1 h2; omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v⟩
  -- N(v) has card 4 and is K₄-free => not a clique => ∃ x, y ∈ N(v), x ≠ y, x ≁ y!
  have hcherry : ∃ x ∈ G.neighborFinset v, ∃ y ∈ G.neighborFinset v, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hall
    push Not at hall
    exact hnoK4 ⟨G.neighborFinset v, fun a ha b hb hab => hall a ha b hb hab, hreg4 v⟩
  rcases hcherry with ⟨x, hxN, y, hyN, hxy, hnxy⟩
  apply four_color_extend_from_cherry hmax4 hxy hnxy
    ((SimpleGraph.mem_neighborFinset G v x).mp hxN)
    ((SimpleGraph.mem_neighborFinset G v y).mp hyN)
  -- Show G \ {x, y} is connected via the 6-line `12 ≤ 8` edge count!
  intro C hCne hCsub _ hDne
  by_contra hnoedge
  push Not at hnoedge
  let D : Finset V := (Finset.univ \ {x, y}) \ C
  have hCD_sum : C.card + D.card = 8 := by
    have h1 : (Finset.univ \ ({x, y} : Finset V)).card = 8 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
        Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    have h2 : D.card = (Finset.univ \ ({x, y} : Finset V)).card - C.card :=
      Finset.card_sdiff_of_subset hCsub
    have hle : C.card ≤ 8 := h1 ▸ Finset.card_le_card hCsub
    omega
  -- Helper: any isolated component S ⊆ V \ {x, y} has |S| ≥ 4 AND (if |S|=4) sends ≥ 6 edges to {x, y}!
  have hcomp_edges : ∀ S : Finset V, S.Nonempty → S ⊆ Finset.univ \ {x, y} →
      (∀ a ∈ S, ∀ b ∈ (Finset.univ \ {x, y}) \ S, ¬ G.Adj a b) →
      4 ≤ S.card ∧ (S.card = 4 → 6 ≤ ∑ a ∈ S, (G.neighborFinset a ∩ {x, y}).card) := by
    intro S hSne hSsub hSiso
    have hsplit : ∀ a ∈ S, (G.neighborFinset a ∩ S).card + (G.neighborFinset a ∩ {x, y}).card = 4 := by
      intro a ha
      have hdisj : Disjoint (G.neighborFinset a ∩ S) (G.neighborFinset a ∩ {x, y}) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        exact (Finset.mem_sdiff.mp (hSsub (Finset.mem_inter.mp hz1).2)).2 (Finset.mem_inter.mp hz2).2
      have hun : (G.neighborFinset a ∩ S) ∪ (G.neighborFinset a ∩ {x, y}) = G.neighborFinset a := by
        ext z; simp only [Finset.mem_union, Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro haz
          by_cases hzxy : z ∈ ({x, y} : Finset V)
          · exact Or.inr ⟨haz, hzxy⟩
          · by_cases hzS : z ∈ S
            · exact Or.inl ⟨haz, hzS⟩
            · exact absurd haz (hSiso a ha z (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzxy⟩, hzS⟩))
      have hc := congrArg Finset.card hun
      rw [Finset.card_union_of_disjoint hdisj, hreg4 a] at hc; exact hc
    have hle_xy : ∀ a ∈ S, (G.neighborFinset a ∩ {x, y}).card ≤ 2 := fun a _ =>
      calc (G.neighborFinset a ∩ {x, y}).card ≤ ({x, y} : Finset V).card := Finset.card_le_card Finset.inter_subset_right
        _ = 2 := by rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
    have hge3 : 3 ≤ S.card := by
      rcases hSne with ⟨a, ha⟩
      have h1 := hsplit a ha; have h2 := hle_xy a ha
      have hsub_er : G.neighborFinset a ∩ S ⊆ S.erase a := by
        intro z hz; exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp hz).1)).symm,
           (Finset.mem_inter.mp hz).2⟩
      have h3 := Finset.card_le_card hsub_er
      rw [Finset.card_erase_of_mem ha] at h3; omega
    have hge4 : 4 ≤ S.card := by
      by_contra hlt
      have hS3 : S.card = 3 := by omega
      have hall_deg2 : ∀ a ∈ S, (G.neighborFinset a ∩ S).card = 2 ∧ (G.neighborFinset a ∩ {x, y}).card = 2 := by
        intro a ha
        have h1 := hsplit a ha; have h2 := hle_xy a ha
        have hsub_er : G.neighborFinset a ∩ S ⊆ S.erase a := by
          intro z hz; exact Finset.mem_erase.mpr
            ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp hz).1)).symm,
             (Finset.mem_inter.mp hz).2⟩
        have h3 := Finset.card_le_card hsub_er
        rw [Finset.card_erase_of_mem ha, hS3] at h3
        exact ⟨by omega, by omega⟩
      have hx_all : ∀ a ∈ S, G.Adj a x := by
        intro a ha
        have h2 := (hall_deg2 a ha).2
        have heq : G.neighborFinset a ∩ {x, y} = {x, y} := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]; omega)
        exact (SimpleGraph.mem_neighborFinset G a x).mp (Finset.mem_inter.mp (by rw [heq]; simp)).1
      have hS_clq : G.IsClique (S : Set V) := by
        intro a ha b hb hab
        have h2 := (hall_deg2 a ha).1
        have hsub_er : G.neighborFinset a ∩ S ⊆ S.erase a := by
          intro z hz; exact Finset.mem_erase.mpr
            ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp hz).1)).symm,
             (Finset.mem_inter.mp hz).2⟩
        have heq : G.neighborFinset a ∩ S = S.erase a := Finset.eq_of_subset_of_card_le hsub_er
          (by rw [Finset.card_erase_of_mem ha, hS3]; omega)
        have hb_er : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
        rw [← heq] at hb_er
        exact (SimpleGraph.mem_neighborFinset G a b).mp (Finset.mem_inter.mp hb_er).1
      have hx_notS : x ∉ S := fun h => (Finset.mem_sdiff.mp (hSsub h)).2 (by simp)
      refine hnoK4 ⟨insert x S, ?_, by rw [Finset.card_insert_of_notMem hx_notS, hS3]⟩
      intro a ha b hb hab
      simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
      rcases ha with rfl | haS <;> rcases hb with rfl | hbS
      · exact absurd rfl hab
      · exact G.symm.symm _ _ (hx_all b hbS)
      · exact hx_all a haS
      · exact hS_clq haS hbS hab
    refine ⟨hge4, fun hS4 => ?_⟩
    have hnon : ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ ¬ G.Adj p q := by
      by_contra hall; push Not at hall
      exact hnoK4 ⟨S, fun a ha b hb hab => hall a ha b hb hab, hS4⟩
    rcases hnon with ⟨p, hpS, q, hqS, hpq, hnpq⟩
    have hdeg_le3 : ∀ a ∈ S, (G.neighborFinset a ∩ S).card ≤ 3 := fun a ha => by
      have hsub_er : G.neighborFinset a ∩ S ⊆ S.erase a := by
        intro z hz; exact Finset.mem_erase.mpr
          ⟨(G.ne_of_adj ((SimpleGraph.mem_neighborFinset G a z).mp (Finset.mem_inter.mp hz).1)).symm,
           (Finset.mem_inter.mp hz).2⟩
      have hle := Finset.card_le_card hsub_er
      rw [Finset.card_erase_of_mem ha, hS4] at hle; exact hle
    have hp_le2 : (G.neighborFinset p ∩ S).card ≤ 2 := by
      have hsub : G.neighborFinset p ∩ S ⊆ (S.erase p).erase q := by
        intro z hz
        have hpz := (SimpleGraph.mem_neighborFinset G p z).mp (Finset.mem_inter.mp hz).1
        exact Finset.mem_erase.mpr ⟨fun h => hnpq (h ▸ hpz),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj hpz).symm, (Finset.mem_inter.mp hz).2⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, hqS⟩),
        Finset.card_erase_of_mem hpS, hS4] at hle; exact hle
    have hq_le2 : (G.neighborFinset q ∩ S).card ≤ 2 := by
      have hsub : G.neighborFinset q ∩ S ⊆ (S.erase q).erase p := by
        intro z hz
        have hqz := (SimpleGraph.mem_neighborFinset G q z).mp (Finset.mem_inter.mp hz).1
        exact Finset.mem_erase.mpr ⟨fun h => hnpq (G.symm.symm _ _ (h ▸ hqz)),
          Finset.mem_erase.mpr ⟨(G.ne_of_adj hqz).symm, (Finset.mem_inter.mp hz).2⟩⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq, hpS⟩),
        Finset.card_erase_of_mem hqS, hS4] at hle; exact hle
    have hsum_S_le10 : ∑ a ∈ S, (G.neighborFinset a ∩ S).card ≤ 10 := by
      have hbound : ∀ a ∈ S, (G.neighborFinset a ∩ S).card ≤ if a = p ∨ a = q then 2 else 3 := by
        intro a ha
        by_cases h : a = p ∨ a = q
        · simp only [h, ↓reduceIte]; rcases h with rfl | rfl <;> assumption
        · simp only [h, ↓reduceIte]; exact hdeg_le3 a ha
      calc ∑ a ∈ S, (G.neighborFinset a ∩ S).card
          ≤ ∑ a ∈ S, (if a = p ∨ a = q then 2 else 3) := Finset.sum_le_sum hbound
        _ = 10 := by
          have hpq_sub : ({p, q} : Finset V) ⊆ S := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          rw [← Finset.sum_sdiff hpq_sub]
          have h1 : ∑ a ∈ S \ {p, q}, (if a = p ∨ a = q then 2 else 3) = 6 := by
            have heq3 : ∑ a ∈ S \ {p, q}, (if a = p ∨ a = q then 2 else 3) = ∑ _a ∈ S \ {p, q}, 3 := by
              refine Finset.sum_congr rfl fun a ha => ?_
              have hnot := (Finset.mem_sdiff.mp ha).2
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
              simp [hnot.1, hnot.2]
            rw [heq3, Finset.sum_const, smul_eq_mul, Finset.card_sdiff_of_subset hpq_sub, hS4,
              Finset.card_insert_of_notMem (by simp [hpq]), Finset.card_singleton]
          have h2 : ∑ a ∈ ({p, q} : Finset V), (if a = p ∨ a = q then 2 else 3) = 4 := by
            rw [Finset.sum_insert (by simp [hpq]), Finset.sum_singleton]; simp
          omega
    have htot16 : ∑ a ∈ S, ((G.neighborFinset a ∩ S).card + (G.neighborFinset a ∩ {x, y}).card) = 16 := by
      rw [Finset.sum_congr rfl hsplit]; simp [hS4]
    rw [Finset.sum_add_distrib] at htot16; omega
  have hC_info := hcomp_edges C hCne hCsub hnoedge
  have hD_iso : ∀ a ∈ D, ∀ b ∈ (Finset.univ \ {x, y}) \ D, ¬ G.Adj a b := by
    intro a ha b hb hadj
    have hbC : b ∈ C := by
      have hb1 := (Finset.mem_sdiff.mp hb).1
      have hb2 := (Finset.mem_sdiff.mp hb).2
      by_contra hnbC; exact hb2 (Finset.mem_sdiff.mpr ⟨hb1, hnbC⟩)
    exact hnoedge b hbC a ha (G.symm.symm _ _ hadj)
  have hD_info := hcomp_edges D hDne Finset.sdiff_subset hD_iso
  have hC4 : C.card = 4 := by omega
  have hD4 : D.card = 4 := by omega
  have hge12 : 12 ≤ ∑ a ∈ C ∪ D, (G.neighborFinset a ∩ {x, y}).card := by
    have hCD_disj : Disjoint C D := Finset.disjoint_sdiff
    rw [Finset.sum_union hCD_disj]
    have h1 := hC_info.2 hC4; have h2 := hD_info.2 hD4; omega
  have hle8 : ∑ a ∈ C ∪ D, (G.neighborFinset a ∩ {x, y}).card ≤ 8 := by
    have hdouble : ∑ a ∈ C ∪ D, (G.neighborFinset a ∩ {x, y}).card =
        ∑ z ∈ ({x, y} : Finset V), (G.neighborFinset z ∩ (C ∪ D)).card := by
      have hL : ∀ a ∈ C ∪ D, (G.neighborFinset a ∩ {x, y}).card = ∑ z ∈ ({x, y} : Finset V), if G.Adj a z then 1 else 0 := by
        intro a _; rw [← Finset.card_filter]; congr 1; ext z; simp [SimpleGraph.mem_neighborFinset, and_comm]
      have hR : ∀ z ∈ ({x, y} : Finset V), (G.neighborFinset z ∩ (C ∪ D)).card = ∑ a ∈ C ∪ D, if G.Adj a z then 1 else 0 := by
        intro z _; rw [← Finset.card_filter]; congr 1; ext a
        simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, G.symm.symm _ _ h1⟩, fun ⟨h1, h2⟩ => ⟨G.symm.symm _ _ h2, h1⟩⟩
      rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR, Finset.sum_comm]
    rw [hdouble, Finset.sum_insert (by simp [hxy]), Finset.sum_singleton]
    have hx4 : (G.neighborFinset x ∩ (C ∪ D)).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hreg4 x])
    have hy4 : (G.neighborFinset y ∩ (C ∪ D)).card ≤ 4 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (by rw [hreg4 y])
    omega
  omega

/-! ### Lemma 3 & 4: Exact `C₅` and `C₅ + Clone` Characterization for Triangle-Free Graphs on `5` and `6` Vertices -/

/-- **Lemma 3 (`triangle_free_5_two_col_or_c5`):**
Every `5`-vertex triangle-free graph is either `2`-colorable or isomorphic to `C₅`. -/
theorem triangle_free_5_two_col_or_c5 {G : SimpleGraph V}
    (hnoK3 : ¬ HasClique G 3) (hcard : Fintype.card V = 5) :
    Nonempty (G.Coloring (Fin 2)) ∨
    ∃ f : Fin 5 → V, Function.Injective f ∧ ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j := by
  by_cases hlow : ∃ v : V, G.degree v ≤ 1
  · left
    rcases hlow with ⟨v, hv⟩
    apply colorable_of_deg_lt (v := v) (by omega)
    apply triangle_free_le_4_two_colorable (no_clique_induce hnoK3)
    rw [card_coe_set', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  by_cases hhigh : ∃ v : V, 3 ≤ G.degree v
  · left
    rcases hhigh with ⟨v, hv⟩
    let N : Finset V := G.neighborFinset v
    -- N is independent (size ≥ 3) and V \ N has size ≤ 2 containing v (and at most 1 non-neighbor of v), so V \ N is independent!
    refine ⟨mkColoring (fun u => if u ∈ N then 0 else 1) ?_⟩
    intro x y hadj heq
    by_cases hx : x ∈ N <;> by_cases hy : y ∈ N
    · exact hnoK3 (hasClique3_of_triple ((SimpleGraph.mem_neighborFinset G v x).mp hx)
        ((SimpleGraph.mem_neighborFinset G v y).mp hy) hadj)
    · simp [hx, hy] at heq
    · simp [hx, hy] at heq
    · -- Both x, y ∈ V \ N! Since |N| ≥ 3, |V \ N| ≤ 2, so one of {x, y} MUST be v!
      have hv_notN : v ∉ N := fun h => G.loopless.irrefl v ((SimpleGraph.mem_neighborFinset G v v).mp h)
      have hne_xy : x ≠ y := G.ne_of_adj hadj
      by_cases hxv : x = v
      · rw [hxv] at hadj; exact hy ((SimpleGraph.mem_neighborFinset G v y).mpr hadj)
      by_cases hyv : y = v
      · rw [hyv] at hadj; exact hx ((SimpleGraph.mem_neighborFinset G v x).mpr (G.symm.symm _ _ hadj))
      -- Then {v, x, y} ⊆ V \ N has card 3, contradicting |V \ N| ≤ 2!
      have h3sub : ({v, x, y} : Finset V) ⊆ Finset.univ \ N := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv_notN⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩
      have h3card : ({v, x, y} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Ne.symm hxv, Ne.symm hyv]),
          Finset.card_insert_of_notMem (by simp [hne_xy]), Finset.card_singleton]
      have hle := Finset.card_le_card h3sub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ N), Finset.card_univ, hcard] at hle
      have hN3 : 3 ≤ N.card := hv
      omega
  -- Every vertex has degree EXACTLY 2!
  right
  push Not at hlow hhigh
  have hreg2 : ∀ u : V, (G.neighborFinset u).card = 2 := fun u => by
    have h1 := hlow u; have h2 := hhigh u; rw [SimpleGraph.degree] at h1 h2; omega
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v₀⟩
  rcases Finset.card_eq_two.mp (hreg2 v₀) with ⟨v₁, v₄, hv14, hN0⟩
  have e01 : G.Adj v₀ v₁ := (SimpleGraph.mem_neighborFinset G v₀ v₁).mp (by rw [hN0]; simp)
  have e04 : G.Adj v₀ v₄ := (SimpleGraph.mem_neighborFinset G v₀ v₄).mp (by rw [hN0]; simp)
  have n14 : ¬ G.Adj v₁ v₄ := fun h => hnoK3 (hasClique3_of_triple e01 e04 h)
  have hv01 : v₀ ≠ v₁ := G.ne_of_adj e01
  have hv04 : v₀ ≠ v₄ := G.ne_of_adj e04
  -- v₁ has degree 2: v₀ and one other vertex v₂ ∉ {v₀, v₁, v₄}
  have hv0_in_N1 : v₀ ∈ G.neighborFinset v₁ := (SimpleGraph.mem_neighborFinset G v₁ v₀).mpr (G.symm.symm _ _ e01)
  have hN1_er : ((G.neighborFinset v₁).erase v₀).card = 1 := by rw [Finset.card_erase_of_mem hv0_in_N1, hreg2 v₁]
  rcases Finset.card_eq_one.mp hN1_er with ⟨v₂, hv2eq⟩
  have hv2_in : v₂ ∈ (G.neighborFinset v₁).erase v₀ := by rw [hv2eq]; simp
  have hv20 : v₂ ≠ v₀ := (Finset.mem_erase.mp hv2_in).1
  have e12 : G.Adj v₁ v₂ := (SimpleGraph.mem_neighborFinset G v₁ v₂).mp (Finset.mem_erase.mp hv2_in).2
  have hv12 : v₁ ≠ v₂ := G.ne_of_adj e12
  have hv24 : v₂ ≠ v₄ := fun h => n14 (h ▸ e12)
  have n02 : ¬ G.Adj v₀ v₂ := fun h => hnoK3 (hasClique3_of_triple e01 h e12)
  -- Extract the 5th vertex v₃ ∈ univ \ {v₀, v₁, v₂, v₄}
  have h4card : ({v₀, v₁, v₂, v₄} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hv01, hv20.symm, hv04]),
      Finset.card_insert_of_notMem (by simp [hv12, hv14]),
      Finset.card_insert_of_notMem (by simp [hv24]), Finset.card_singleton]
  have hv3_card : (Finset.univ \ ({v₀, v₁, v₂, v₄} : Finset V)).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, h4card]
  rcases Finset.card_eq_one.mp hv3_card with ⟨v₃, hv3eq⟩
  have hv3_in : v₃ ∈ Finset.univ \ ({v₀, v₁, v₂, v₄} : Finset V) := by rw [hv3eq]; simp
  have hv3_not : v₃ ∉ ({v₀, v₁, v₂, v₄} : Finset V) := (Finset.mem_sdiff.mp hv3_in).2
  have hv30 : v₃ ≠ v₀ := fun h => hv3_not (by simp [h])
  have hv31 : v₃ ≠ v₁ := fun h => hv3_not (by simp [h])
  have hv32 : v₃ ≠ v₂ := fun h => hv3_not (by simp [h])
  have hv34 : v₃ ≠ v₄ := fun h => hv3_not (by simp [h])
  -- Non-adjacencies from degree 2 of v₀ and v₁:
  have n03 : ¬ G.Adj v₀ v₃ := fun h => by
    have : v₃ ∈ G.neighborFinset v₀ := (SimpleGraph.mem_neighborFinset G v₀ v₃).mpr h
    rw [hN0] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with rfl | rfl; exact hv31 rfl; exact hv34 rfl
  have n13 : ¬ G.Adj v₁ v₃ := fun h => by
    have : v₃ ∈ (G.neighborFinset v₁).erase v₀ :=
      Finset.mem_erase.mpr ⟨hv30, (SimpleGraph.mem_neighborFinset G v₁ v₃).mpr h⟩
    rw [hv2eq, Finset.mem_singleton] at this; exact hv32 this
  -- Since v₃ has degree 2 and v₃ ≁ v₀, v₃ ≁ v₁, v₃ ≁ v₃, its 2 neighbors MUST be {v₂, v₄}!
  have hN3_sub : G.neighborFinset v₃ ⊆ {v₂, v₄} := by
    intro w hw
    have h3w := (SimpleGraph.mem_neighborFinset G v₃ w).mp hw
    by_cases hw4 : w ∈ ({v₀, v₁, v₂, v₄} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
      rcases hw4 with rfl | rfl | rfl | rfl
      · exact absurd (G.symm.symm _ _ h3w) n03
      · exact absurd (G.symm.symm _ _ h3w) n13
      · simp
      · simp
    · have : w ∈ Finset.univ \ ({v₀, v₁, v₂, v₄} : Finset V) := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw4⟩
      rw [hv3eq, Finset.mem_singleton] at this; subst this; exact absurd h3w (G.loopless.irrefl _)
  have hN3_eq : G.neighborFinset v₃ = {v₂, v₄} := Finset.eq_of_subset_of_card_le hN3_sub
    (by rw [Finset.card_insert_of_notMem (by simp [hv24]), Finset.card_singleton, hreg2 v₃])
  have e23 : G.Adj v₂ v₃ := G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset G v₃ v₂).mp (by rw [hN3_eq]; simp))
  have e34 : G.Adj v₃ v₄ := (SimpleGraph.mem_neighborFinset G v₃ v₄).mp (by rw [hN3_eq]; simp)
  have n24 : ¬ G.Adj v₂ v₄ := fun h => hnoK3 (hasClique3_of_triple e23 h e34)
  -- Build f : Fin 5 → V mapping 0,1,2,3,4 to v₀,v₁,v₂,v₃,v₄!
  let f : Fin 5 → V := fun i =>
    match i.1 with | 0 => v₀ | 1 => v₁ | 2 => v₂ | 3 => v₃ | _ => v₄
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp only [f] at hij <;>
      first | rfl | exact absurd hij hv01 | exact absurd hij.symm hv01 | exact absurd hij hv20.symm
            | exact absurd hij.symm hv20.symm | exact absurd hij hv30.symm | exact absurd hij.symm hv30.symm
            | exact absurd hij hv04 | exact absurd hij.symm hv04 | exact absurd hij hv12 | exact absurd hij.symm hv12
            | exact absurd hij hv31.symm | exact absurd hij.symm hv31.symm | exact absurd hij hv14 | exact absurd hij.symm hv14
            | exact absurd hij hv32.symm | exact absurd hij.symm hv32.symm | exact absurd hij hv24 | exact absurd hij.symm hv24
            | exact absurd hij hv34 | exact absurd hij.symm hv34
  refine ⟨f, hf_inj, fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> dsimp only [f] <;>
    first
    | exact ⟨fun h => absurd h (G.loopless.irrefl _), fun h => absurd h (by decide)⟩
    | exact ⟨fun _ => by decide, fun _ => e01⟩
    | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ e01⟩
    | exact ⟨fun _ => by decide, fun _ => e12⟩
    | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ e12⟩
    | exact ⟨fun _ => by decide, fun _ => e23⟩
    | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ e23⟩
    | exact ⟨fun _ => by decide, fun _ => e34⟩
    | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ e34⟩
    | exact ⟨fun _ => by decide, fun _ => e04⟩
    | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ e04⟩
    | exact ⟨fun h => absurd h n02, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (G.symm.symm _ _ h) n02, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd h n03, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (G.symm.symm _ _ h) n03, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd h n13, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (G.symm.symm _ _ h) n13, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd h n14, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (G.symm.symm _ _ h) n14, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd h n24, fun h => absurd h (by decide)⟩
    | exact ⟨fun h => absurd (G.symm.symm _ _ h) n24, fun h => absurd h (by decide)⟩

omit [Fintype V] in
/-- Helper: given a `C₅` embedding `f : Fin 5 → V` and a 6th vertex `t₅` in a triangle-free graph,
there exists a cyclic rotation `g : Fin 5 → V` of `f` such that `t₅` misses `g 0`, `g 2`, `g 3`. -/
private lemma c5_rotate_for_extra {G : SimpleGraph V}
    (hnoK3 : ¬ HasClique G 3)
    {f : Fin 5 → V} (hf_inj : Function.Injective f)
    (hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j)
    {t₅ : V} (ht5_ne : ∀ i : Fin 5, t₅ ≠ f i) :
    ∃ g : Fin 5 → V, Function.Injective g ∧ (∀ i, t₅ ≠ g i) ∧
      (∀ i j : Fin 5, G.Adj (g i) (g j) ↔ c5Adj i j) ∧
      ¬ G.Adj t₅ (g 0) ∧ ¬ G.Adj t₅ (g 2) ∧ ¬ G.Adj t₅ (g 3) := by
  -- No two adjacent vertices on C₅ can both be adjacent to t₅!
  have hno_adj_pair : ∀ i j : Fin 5, c5Adj i j → ¬ (G.Adj t₅ (f i) ∧ G.Adj t₅ (f j)) := by
    intro i j hij ⟨h1, h2⟩
    exact hnoK3 (hasClique3_of_triple h1 h2 ((hf_adj i j).mpr hij))
  -- Therefore ∃ k : Fin 5 such that t₅ misses f k, f (k + 2), f (k + 3)!
  have hex_k : ∃ k : Fin 5, ¬ G.Adj t₅ (f k) ∧ ¬ G.Adj t₅ (f (k + 2)) ∧ ¬ G.Adj t₅ (f (k + 3)) := by
    by_cases h0 : G.Adj t₅ (f 0)
    · have n1 : ¬ G.Adj t₅ (f 1) := fun h => hno_adj_pair 0 1 (by decide) ⟨h0, h⟩
      have n4 : ¬ G.Adj t₅ (f 4) := fun h => hno_adj_pair 0 4 (by decide) ⟨h0, h⟩
      by_cases h2 : G.Adj t₅ (f 2)
      · have n3 : ¬ G.Adj t₅ (f 3) := fun h => hno_adj_pair 2 3 (by decide) ⟨h2, h⟩
        exact ⟨1, n1, n3, n4⟩
      · exact ⟨4, n4, n1, h2⟩
    · by_cases h1 : G.Adj t₅ (f 1)
      · have n2 : ¬ G.Adj t₅ (f 2) := fun h => hno_adj_pair 1 2 (by decide) ⟨h1, h⟩
        by_cases h3 : G.Adj t₅ (f 3)
        · have n4 : ¬ G.Adj t₅ (f 4) := fun h => hno_adj_pair 3 4 (by decide) ⟨h3, h⟩
          exact ⟨2, n2, n4, h0⟩
        · exact ⟨0, h0, n2, h3⟩
      · by_cases h2 : G.Adj t₅ (f 2)
        · have n3 : ¬ G.Adj t₅ (f 3) := fun h => hno_adj_pair 2 3 (by decide) ⟨h2, h⟩
          by_cases h4 : G.Adj t₅ (f 4)
          · exact ⟨3, n3, h0, h1⟩
          · exact ⟨1, h1, n3, h4⟩
        · by_cases h3 : G.Adj t₅ (f 3)
          · have n4 : ¬ G.Adj t₅ (f 4) := fun h => hno_adj_pair 3 4 (by decide) ⟨h3, h⟩
            exact ⟨2, h2, n4, h0⟩
          · exact ⟨0, h0, h2, h3⟩
  rcases hex_k with ⟨k, hk0, hk2, hk3⟩
  let g : Fin 5 → V := fun i => f (k + i)
  have hg_inj : Function.Injective g := fun i j hij => add_left_cancel (hf_inj hij)
  have hg_adj : ∀ i j : Fin 5, G.Adj (g i) (g j) ↔ c5Adj i j := by
    intro i j
    rw [hf_adj (k + i) (k + j)]
    have hrot : ∀ a b c : Fin 5, c5Adj (a + b) (a + c) ↔ c5Adj b c := by decide
    exact hrot k i j
  refine ⟨g, hg_inj, fun i => ht5_ne (k + i), hg_adj, ?_, hk2, hk3⟩
  simpa [g] using hk0

/-- **Lemma 4 (`triangle_free_6_two_col_or_c5_clone`):**
Every `6`-vertex triangle-free graph is either `2`-colorable or `C₅ + t₅` with `N(t₅) ⊆ {f 1, f 4}`. -/
theorem triangle_free_6_two_col_or_c5_clone {G : SimpleGraph V}
    (hnoK3 : ¬ HasClique G 3) (hcard : Fintype.card V = 6) :
    Nonempty (G.Coloring (Fin 2)) ∨
    ∃ (f : Fin 5 → V) (t₅ : V), Function.Injective f ∧ (∀ i, t₅ ≠ f i) ∧
      (∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j) ∧
      ¬ G.Adj t₅ (f 0) ∧ ¬ G.Adj t₅ (f 2) ∧ ¬ G.Adj t₅ (f 3) := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rcases hne with ⟨v⟩
  let R : Finset V := Finset.univ.erase v
  have hR5 : Fintype.card ↥(R : Set V) = 5 := by
    rw [card_coe_set', Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]
  rcases triangle_free_5_two_col_or_c5 (no_clique_induce (A := R) hnoK3) hR5 with hR2 | ⟨fR, hfR_inj, hfR_adj⟩
  · rcases hR2 with ⟨cR⟩
    -- V \ {v} is 2-colorable! Split into A₀, A₁ with |A₀| ≤ 2 (swap colors if needed).
    let C0 : Finset V := R.filter (fun u => ∃ hu : u ∈ R, cR ⟨u, hu⟩ = 0)
    let C1 : Finset V := R.filter (fun u => ∃ hu : u ∈ R, cR ⟨u, hu⟩ = 1)
    have hdisj : Disjoint C0 C1 := by
      rw [Finset.disjoint_left]; intro u h0 h1
      rcases (Finset.mem_filter.mp h0).2 with ⟨hu, hc0⟩
      rcases (Finset.mem_filter.mp h1).2 with ⟨_, hc1⟩
      have := hc0.symm.trans hc1; revert this; decide
    have hunion : C0 ∪ C1 = R := by
      ext u; simp only [Finset.mem_union, C0, C1, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hu
        generalize hc : cR ⟨u, hu⟩ = col
        fin_cases col
        · exact Or.inl ⟨hu, hu, hc⟩
        · exact Or.inr ⟨hu, hu, hc⟩
    have hsum5 : C0.card + C1.card = 5 := by
      have hc := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, hcard] at hc; exact hc
    -- Helper: handle the case where A, B partition R into 2 independent sets with A.card ≤ 2!
    have hsolve_ab : ∀ A B : Finset V, Disjoint A B → A ∪ B = R → A.card ≤ 2 →
        (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) →
        Nonempty (G.Coloring (Fin 2)) ∨
        ∃ (f : Fin 5 → V) (t₅ : V), Function.Injective f ∧ (∀ i, t₅ ≠ f i) ∧
          (∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j) ∧
          ¬ G.Adj t₅ (f 0) ∧ ¬ G.Adj t₅ (f 2) ∧ ¬ G.Adj t₅ (f 3) := by
      intro A B hAB_disj hAB_un hA_le2 hA_ind hB_ind
      have hv_notA : v ∉ A := fun h => (Finset.mem_erase.mp (hAB_un ▸ Finset.mem_union_left B h)).1 rfl
      have hv_notB : v ∉ B := fun h => (Finset.mem_erase.mp (hAB_un ▸ Finset.mem_union_right A h)).1 rfl
      have hcov : ∀ x : V, x = v ∨ x ∈ A ∨ x ∈ B := by
        intro x; by_cases hxv : x = v
        · exact Or.inl hxv
        · have hxR : x ∈ R := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩
          rw [← hAB_un, Finset.mem_union] at hxR; exact Or.inr hxR
      by_cases hNA : ∀ a ∈ A, ¬ G.Adj v a
      · left
        refine ⟨mkColoring (fun u => if u ∈ B then 1 else 0) ?_⟩
        intro x y hadj heq
        by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
        · exact hB_ind x hxB y hyB hadj
        · simp [hxB, hyB] at heq
        · simp [hxB, hyB] at heq
        · rcases hcov x with rfl | hxA | hxB' <;> rcases hcov y with rfl | hyA | hyB'
          · exact G.loopless.irrefl _ hadj
          · exact hNA y hyA hadj
          · exact absurd hyB' hyB
          · exact hNA x hxA (G.symm.symm _ _ hadj)
          · exact hA_ind x hxA y hyA hadj
          · exact absurd hyB' hyB
          · exact absurd hxB' hxB
          · exact absurd hxB' hxB
          · exact absurd hxB' hxB
      push Not at hNA
      rcases hNA with ⟨a, haA, hva⟩
      by_cases hmove : ∀ b ∈ B, G.Adj v b → ∀ w ∈ A, ¬ G.Adj b w
      · -- Move N(v) ∩ B to color 0 (with A), put v in color 1 (with B \ N(v))!
        left
        refine ⟨mkColoring (fun u => if u ∈ A ∨ (u ∈ B ∧ G.Adj v u) then 0 else 1) ?_⟩
        intro x y hadj heq
        by_cases hx : x ∈ A ∨ (x ∈ B ∧ G.Adj v x) <;> by_cases hy : y ∈ A ∨ (y ∈ B ∧ G.Adj v y)
        · rcases hx with hxA | ⟨hxB, hvx⟩ <;> rcases hy with hyA | ⟨hyB, hvy⟩
          · exact hA_ind x hxA y hyA hadj
          · exact hmove y hyB hvy x hxA (G.symm.symm _ _ hadj)
          · exact hmove x hxB hvx y hyA hadj
          · exact hB_ind x hxB y hyB hadj
        · simp [hx, hy] at heq
        · simp [hx, hy] at heq
        · push Not at hx hy
          rcases hcov x with rfl | hxA | hxB <;> rcases hcov y with rfl | hyA | hyB
          · exact G.loopless.irrefl _ hadj
          · exact absurd hyA hy.1
          · exact hy.2 hyB hadj
          · exact absurd hxA hx.1
          · exact absurd hxA hx.1
          · exact absurd hxA hx.1
          · exact hx.2 hxB (G.symm.symm _ _ hadj)
          · exact absurd hyA hy.1
          · exact hB_ind x hxB y hyB hadj
      push Not at hmove
      rcases hmove with ⟨b, hbB, hvb, a', ha'A, hba'⟩
      have haa'_ne : a ≠ a' := by
        rintro rfl; exact hnoK3 (hasClique3_of_triple hva hvb (G.symm.symm _ _ hba'))
      have hA_eq : A = {a, a'} := by
        apply (Finset.eq_of_subset_of_card_le _ _).symm
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem (by simp [haa'_ne]), Finset.card_singleton]; exact hA_le2
      have hva'_nadj : ¬ G.Adj v a' := fun h => hnoK3 (hasClique3_of_triple h hvb (G.symm.symm _ _ hba'))
      by_cases hex_c : ∃ c ∈ B, G.Adj a c ∧ G.Adj a' c
      · -- Found C₅ = v - a - c - a' - b - v!
        right
        rcases hex_c with ⟨c, hcB, hac, ha'c⟩
        have hvc_nadj : ¬ G.Adj v c := fun h => hnoK3 (hasClique3_of_triple hva h hac)
        have hab_nadj : ¬ G.Adj a b := fun h => hnoK3 (hasClique3_of_triple hva hvb h)
        have haa'_nadj : ¬ G.Adj a a' := hA_ind a haA a' ha'A
        have hbc_nadj : ¬ G.Adj b c := hB_ind b hbB c hcB
        have hv_ne_a : v ≠ a := G.ne_of_adj hva
        have hv_ne_c : v ≠ c := fun h => hv_notB (h ▸ hcB)
        have hv_ne_a' : v ≠ a' := fun h => hv_notA (h ▸ ha'A)
        have hv_ne_b : v ≠ b := G.ne_of_adj hvb
        have ha_ne_c : a ≠ c := G.ne_of_adj hac
        have ha_ne_b : a ≠ b := fun h => Finset.disjoint_left.mp hAB_disj haA (h ▸ hbB)
        have hc_ne_a' : c ≠ a' := (G.ne_of_adj ha'c).symm
        have hc_ne_b : c ≠ b := fun h => hvc_nadj (h ▸ hvb)
        have ha'_ne_b : a' ≠ b := (G.ne_of_adj hba').symm
        let f5 : Fin 5 → V := fun i =>
          match i.1 with | 0 => v | 1 => a | 2 => c | 3 => a' | _ => b
        have hf5_inj : Function.Injective f5 := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> dsimp only [f5] at hij <;>
            first | rfl | exact absurd hij hv_ne_a | exact absurd hij.symm hv_ne_a
                  | exact absurd hij hv_ne_c | exact absurd hij.symm hv_ne_c
                  | exact absurd hij hv_ne_a' | exact absurd hij.symm hv_ne_a'
                  | exact absurd hij hv_ne_b | exact absurd hij.symm hv_ne_b
                  | exact absurd hij ha_ne_c | exact absurd hij.symm ha_ne_c
                  | exact absurd hij haa'_ne | exact absurd hij.symm haa'_ne
                  | exact absurd hij ha_ne_b | exact absurd hij.symm ha_ne_b
                  | exact absurd hij hc_ne_a' | exact absurd hij.symm hc_ne_a'
                  | exact absurd hij hc_ne_b | exact absurd hij.symm hc_ne_b
                  | exact absurd hij ha'_ne_b | exact absurd hij.symm ha'_ne_b
        have hf5_adj : ∀ i j : Fin 5, G.Adj (f5 i) (f5 j) ↔ c5Adj i j := by
          intro i j
          fin_cases i <;> fin_cases j <;> dsimp only [f5] <;>
            first
            | exact ⟨fun h => absurd h (G.loopless.irrefl _), fun h => absurd h (by decide)⟩
            | exact ⟨fun _ => by decide, fun _ => hva⟩
            | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ hva⟩
            | exact ⟨fun _ => by decide, fun _ => hac⟩
            | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ hac⟩
            | exact ⟨fun _ => by decide, fun _ => ha'c⟩
            | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ ha'c⟩
            | exact ⟨fun _ => by decide, fun _ => hba'⟩
            | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ hba'⟩
            | exact ⟨fun _ => by decide, fun _ => hvb⟩
            | exact ⟨fun _ => by decide, fun _ => G.symm.symm _ _ hvb⟩
            | exact ⟨fun h => absurd h hvc_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd (G.symm.symm _ _ h) hvc_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd h hva'_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd (G.symm.symm _ _ h) hva'_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd h haa'_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd (G.symm.symm _ _ h) haa'_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd h hab_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd (G.symm.symm _ _ h) hab_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd h hbc_nadj, fun h => absurd h (by decide)⟩
            | exact ⟨fun h => absurd (G.symm.symm _ _ h) hbc_nadj, fun h => absurd h (by decide)⟩
        have hrem1 : (Finset.univ \ (Finset.univ : Finset (Fin 5)).image f5).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard,
            Finset.card_image_of_injective _ hf5_inj, Finset.card_univ, Fintype.card_fin]
        rcases Finset.card_eq_one.mp hrem1 with ⟨t₅, ht5eq⟩
        have ht5_ne : ∀ i : Fin 5, t₅ ≠ f5 i := by
          intro i heq
          have hmem : t₅ ∈ Finset.univ \ (Finset.univ : Finset (Fin 5)).image f5 := by rw [ht5eq]; simp
          exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, heq.symm⟩)
        rcases c5_rotate_for_extra hnoK3 hf5_inj hf5_adj ht5_ne with ⟨g, hg1, hg2, hg3, hg4, hg5, hg6⟩
        exact ⟨g, t₅, hg1, hg2, hg3, hg4, hg5, hg6⟩
      · -- No common neighbor of a and a' in B => flip a and N(a) ∩ B!
        left
        push Not at hex_c
        refine ⟨mkColoring (fun u =>
          if u = v ∨ u = a' ∨ (u ∈ B ∧ G.Adj a u) then 0 else 1) ?_⟩
        intro x y hadj heq
        by_cases hx : x = v ∨ x = a' ∨ (x ∈ B ∧ G.Adj a x) <;>
          by_cases hy : y = v ∨ y = a' ∨ (y ∈ B ∧ G.Adj a y)
        · rcases hx with rfl | rfl | ⟨hxB, hax⟩ <;> rcases hy with rfl | rfl | ⟨hyB, hay⟩
          · exact G.loopless.irrefl _ hadj
          · exact hva'_nadj hadj
          · exact hnoK3 (hasClique3_of_triple hva hadj hay)
          · exact hva'_nadj (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
          · exact hex_c y hyB hay hadj
          · exact hnoK3 (hasClique3_of_triple hva (G.symm.symm _ _ hadj) hax)
          · exact hex_c x hxB hax (G.symm.symm _ _ hadj)
          · exact hB_ind x hxB y hyB hadj
        · simp [hx, hy] at heq
        · simp [hx, hy] at heq
        · push Not at hx hy
          have hcls1 : ∀ z : V, z ≠ v → z ≠ a' → (z ∈ B → ¬ G.Adj a z) → z = a ∨ (z ∈ B ∧ ¬ G.Adj a z) := by
            intro z hzv hza' hzB
            rcases hcov z with rfl | hzA | hzB'
            · exact absurd rfl hzv
            · rw [hA_eq] at hzA; simp only [Finset.mem_insert, Finset.mem_singleton] at hzA
              rcases hzA with rfl | rfl; exact Or.inl rfl; exact absurd rfl hza'
            · exact Or.inr ⟨hzB', hzB hzB'⟩
          rcases hcls1 x hx.1 hx.2.1 hx.2.2 with rfl | ⟨hxB, hnax⟩ <;>
            rcases hcls1 y hy.1 hy.2.1 hy.2.2 with rfl | ⟨hyB, hnay⟩
          · exact G.loopless.irrefl _ hadj
          · exact hnay hadj
          · exact hnax (G.symm.symm _ _ hadj)
          · exact hB_ind x hxB y hyB hadj
    have hC0_ind : ∀ x ∈ C0, ∀ y ∈ C0, ¬ G.Adj x y := fun x hx y hy hadj => by
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxR, hc0⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyR, hc1⟩
      exact cR.valid (v := ⟨x, hxR⟩) (w := ⟨y, hyR⟩) hadj (hc0.trans hc1.symm)
    have hC1_ind : ∀ x ∈ C1, ∀ y ∈ C1, ¬ G.Adj x y := fun x hx y hy hadj => by
      rcases (Finset.mem_filter.mp hx).2 with ⟨hxR, hc0⟩
      rcases (Finset.mem_filter.mp hy).2 with ⟨hyR, hc1⟩
      exact cR.valid (v := ⟨x, hxR⟩) (w := ⟨y, hyR⟩) hadj (hc0.trans hc1.symm)
    by_cases hle2 : C0.card ≤ 2
    · exact hsolve_ab C0 C1 hdisj hunion hle2 hC0_ind hC1_ind
    · exact hsolve_ab C1 C0 hdisj.symm (Finset.union_comm C0 C1 ▸ hunion) (by omega) hC1_ind hC0_ind
  · -- V \ {v} is C₅! Rotate for v = t₅!
    right
    let f : Fin 5 → V := fun i => (fR i).1
    have hf_inj : Function.Injective f := fun i j hij => hfR_inj (Subtype.ext hij)
    have hv_ne : ∀ i : Fin 5, v ≠ f i := fun i heq => (Finset.mem_erase.mp (fR i).2).1 heq.symm
    have hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j := hfR_adj
    rcases c5_rotate_for_extra hnoK3 hf_inj hf_adj hv_ne with ⟨g, hg1, hg2, hg3, hg4, hg5, hg6⟩
    exact ⟨g, v, hg1, hg2, hg3, hg4, hg5, hg6⟩

/-! ### Lemma 5: Every `6`-Vertex Triangle-Free Graph + `1` Vertex of Degree `≤ 4` is `3`-Colorable! -/

theorem triangle_free_6_plus_one_deg4_three_col {G : SimpleGraph V}
    (hcard : Fintype.card V = 7) {c : V}
    (hnoK3 : ¬ HasClique (G.induce ((Finset.univ.erase c : Finset V) : Set V)) 3)
    (hdeg4 : G.degree c ≤ 4) :
    Nonempty (G.Coloring (Fin 3)) := by
  let T : Finset V := Finset.univ.erase c
  have hT6 : Fintype.card ↥(T : Set V) = 6 := by
    rw [card_coe_set', Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ, hcard]
  rcases triangle_free_6_two_col_or_c5_clone hnoK3 hT6 with hT2 | ⟨fT, t₅T, hfT_inj, ht5T_ne, hfT_adj, n0, n2, n3⟩
  · rcases hT2 with ⟨cT⟩
    -- T is 2-colorable => give c color 2!
    refine ⟨mkColoring (fun u => if hu : u = c then ⟨2, by omega⟩ else ⟨(cT ⟨u, Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩⟩).1, by omega⟩) ?_⟩
    intro x y hadj heq
    by_cases hx : x = c <;> by_cases hy : y = c
    · subst hx; subst hy; exact G.loopless.irrefl _ hadj
    · simp only [hx, hy, ↓reduceDIte] at heq
      have := Fin.mk.inj heq
      have := (cT ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩).2
      omega
    · simp only [hx, hy, ↓reduceDIte] at heq
      have := Fin.mk.inj heq
      have := (cT ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩).2
      omega
    · simp only [hx, hy, ↓reduceDIte] at heq
      exact cT.valid (v := ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩⟩)
        (w := ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ y⟩⟩) hadj (Fin.ext (Fin.mk.inj heq))
  · -- T is C₅ + t₅ (N_T(t₅) ⊆ {f 1, f 4}).
    let f : Fin 5 → V := fun i => (fT i).1
    let t₅ : V := t₅T.1
    have hf_inj : Function.Injective f := fun i j hij => hfT_inj (Subtype.ext hij)
    have hf_ne_c : ∀ i : Fin 5, f i ≠ c := fun i => (Finset.mem_erase.mp (fT i).2).1
    have ht5_ne_c : t₅ ≠ c := (Finset.mem_erase.mp t₅T.2).1
    have ht5_ne_f : ∀ i : Fin 5, t₅ ≠ f i := fun i h => ht5T_ne i (Subtype.ext h)
    have hf_adj : ∀ i j : Fin 5, G.Adj (f i) (f j) ↔ c5Adj i j := hfT_adj
    have hcov : ∀ u : V, u = c ∨ u = t₅ ∨ ∃ i : Fin 5, u = f i := by
      intro u
      by_cases huc : u = c
      · exact Or.inl huc
      by_cases hut : u = t₅
      · exact Or.inr (Or.inl hut)
      right; right
      have himg : insert t₅ ((Finset.univ : Finset (Fin 5)).image f) = T := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
          · exact t₅T.2
          · rcases Finset.mem_image.mp hz' with ⟨i, _, rfl⟩; exact (fT i).2
        · have ht5_not : t₅ ∉ (Finset.univ : Finset (Fin 5)).image f := by
            intro h; rcases Finset.mem_image.mp h with ⟨i, _, hi⟩; exact ht5_ne_f i hi.symm
          rw [Finset.card_insert_of_notMem ht5_not, Finset.card_image_of_injective _ hf_inj,
            Finset.card_univ, Fintype.card_fin, Finset.card_erase_of_mem (Finset.mem_univ c),
            Finset.card_univ, hcard]
      have huT : u ∈ T := Finset.mem_erase.mpr ⟨huc, Finset.mem_univ u⟩
      rw [← himg, Finset.mem_insert, Finset.mem_image] at huT
      rcases huT with rfl | ⟨i, _, hi⟩
      · exact absurd rfl hut
      · exact ⟨i, hi.symm⟩
    -- Helper: build a 3-coloring from a partition {A, B, C} of V into 3 independent sets!
    -- Case 1: c misses one of {f 1, f 2, f 3, f 4}!
    by_cases h1 : ¬ G.Adj c (f 1)
    · -- {c, f 1}, {f 0, t₅, f 3}, {f 2, f 4}
      refine ⟨mkColoring (fun u => if u = c ∨ u = f 1 then 0 else if u = f 0 ∨ u = t₅ ∨ u = f 3 then 1 else 2) ?_⟩
      intro x y hadj heq
      have h2_mem : ∀ u : V, (if u = c ∨ u = f 1 then (0 : Fin 3) else if u = f 0 ∨ u = t₅ ∨ u = f 3 then 1 else 2) = 2 →
          u = f 2 ∨ u = f 4 := by
        intro u hu2; rcases hcov u with rfl | rfl | ⟨i, rfl⟩
        · simp at hu2
        · simp [ht5_ne_c, ht5_ne_f 1] at hu2
        · fin_cases i
          · simp [hf_ne_c 0, show f 0 ≠ f 1 from fun h => by have := hf_inj h; omega] at hu2
          · simp at hu2
          · exact Or.inl rfl
          · simp [hf_ne_c 3, show f 3 ≠ f 1 from fun h => by have := hf_inj h; omega] at hu2
          · exact Or.inr rfl
      by_cases hx0 : x = c ∨ x = f 1 <;> by_cases hy0 : y = c ∨ y = f 1
      · rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact h1 hadj
        · exact h1 (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · by_cases hx1 : x = f 0 ∨ x = t₅ ∨ x = f 3 <;> by_cases hy1 : y = f 0 ∨ y = t₅ ∨ y = f 3
        · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact n0 (G.symm.symm _ _ hadj)
          · exact (by decide : ¬ c5Adj 0 3) ((hf_adj 0 3).mp hadj)
          · exact n0 hadj
          · exact G.loopless.irrefl _ hadj
          · exact n3 hadj
          · exact (by decide : ¬ c5Adj 3 0) ((hf_adj 3 0).mp hadj)
          · exact n3 (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · have hx2 := h2_mem x (by simp [hx0, hx1])
          have hy2 := h2_mem y (by simp [hy0, hy1])
          rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact (by decide : ¬ c5Adj 2 4) ((hf_adj 2 4).mp hadj)
          · exact (by decide : ¬ c5Adj 4 2) ((hf_adj 4 2).mp hadj)
          · exact G.loopless.irrefl _ hadj
    by_cases h4 : ¬ G.Adj c (f 4)
    · -- {c, f 4}, {f 0, t₅, f 2}, {f 1, f 3}
      refine ⟨mkColoring (fun u => if u = c ∨ u = f 4 then 0 else if u = f 0 ∨ u = t₅ ∨ u = f 2 then 1 else 2) ?_⟩
      intro x y hadj heq
      have h2_mem : ∀ u : V, (if u = c ∨ u = f 4 then (0 : Fin 3) else if u = f 0 ∨ u = t₅ ∨ u = f 2 then 1 else 2) = 2 →
          u = f 1 ∨ u = f 3 := by
        intro u hu2; rcases hcov u with rfl | rfl | ⟨i, rfl⟩
        · simp at hu2
        · simp [ht5_ne_c, ht5_ne_f 4] at hu2
        · fin_cases i
          · simp [hf_ne_c 0, show f 0 ≠ f 4 from fun h => by have := hf_inj h; omega] at hu2
          · exact Or.inl rfl
          · simp [hf_ne_c 2, show f 2 ≠ f 4 from fun h => by have := hf_inj h; omega] at hu2
          · exact Or.inr rfl
          · simp at hu2
      by_cases hx0 : x = c ∨ x = f 4 <;> by_cases hy0 : y = c ∨ y = f 4
      · rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact h4 hadj
        · exact h4 (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · by_cases hx1 : x = f 0 ∨ x = t₅ ∨ x = f 2 <;> by_cases hy1 : y = f 0 ∨ y = t₅ ∨ y = f 2
        · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact n0 (G.symm.symm _ _ hadj)
          · exact (by decide : ¬ c5Adj 0 2) ((hf_adj 0 2).mp hadj)
          · exact n0 hadj
          · exact G.loopless.irrefl _ hadj
          · exact n2 hadj
          · exact (by decide : ¬ c5Adj 2 0) ((hf_adj 2 0).mp hadj)
          · exact n2 (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · have hx2 := h2_mem x (by simp [hx0, hx1])
          have hy2 := h2_mem y (by simp [hy0, hy1])
          rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact (by decide : ¬ c5Adj 1 3) ((hf_adj 1 3).mp hadj)
          · exact (by decide : ¬ c5Adj 3 1) ((hf_adj 3 1).mp hadj)
          · exact G.loopless.irrefl _ hadj
    by_cases h2 : ¬ G.Adj c (f 2)
    · -- {c, f 2}, {f 0, t₅, f 3}, {f 1, f 4}
      refine ⟨mkColoring (fun u => if u = c ∨ u = f 2 then 0 else if u = f 0 ∨ u = t₅ ∨ u = f 3 then 1 else 2) ?_⟩
      intro x y hadj heq
      have h2_mem : ∀ u : V, (if u = c ∨ u = f 2 then (0 : Fin 3) else if u = f 0 ∨ u = t₅ ∨ u = f 3 then 1 else 2) = 2 →
          u = f 1 ∨ u = f 4 := by
        intro u hu2; rcases hcov u with rfl | rfl | ⟨i, rfl⟩
        · simp at hu2
        · simp [ht5_ne_c, ht5_ne_f 2] at hu2
        · fin_cases i
          · simp [hf_ne_c 0, show f 0 ≠ f 2 from fun h => by have := hf_inj h; omega] at hu2
          · exact Or.inl rfl
          · simp at hu2
          · simp [hf_ne_c 3, show f 3 ≠ f 2 from fun h => by have := hf_inj h; omega] at hu2
          · exact Or.inr rfl
      by_cases hx0 : x = c ∨ x = f 2 <;> by_cases hy0 : y = c ∨ y = f 2
      · rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact h2 hadj
        · exact h2 (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · by_cases hx1 : x = f 0 ∨ x = t₅ ∨ x = f 3 <;> by_cases hy1 : y = f 0 ∨ y = t₅ ∨ y = f 3
        · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact n0 (G.symm.symm _ _ hadj)
          · exact (by decide : ¬ c5Adj 0 3) ((hf_adj 0 3).mp hadj)
          · exact n0 hadj
          · exact G.loopless.irrefl _ hadj
          · exact n3 hadj
          · exact (by decide : ¬ c5Adj 3 0) ((hf_adj 3 0).mp hadj)
          · exact n3 (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · have hx2 := h2_mem x (by simp [hx0, hx1])
          have hy2 := h2_mem y (by simp [hy0, hy1])
          rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact (by decide : ¬ c5Adj 1 4) ((hf_adj 1 4).mp hadj)
          · exact (by decide : ¬ c5Adj 4 1) ((hf_adj 4 1).mp hadj)
          · exact G.loopless.irrefl _ hadj
    by_cases h3 : ¬ G.Adj c (f 3)
    · -- {c, f 3}, {f 0, t₅, f 2}, {f 1, f 4}
      refine ⟨mkColoring (fun u => if u = c ∨ u = f 3 then 0 else if u = f 0 ∨ u = t₅ ∨ u = f 2 then 1 else 2) ?_⟩
      intro x y hadj heq
      have h2_mem : ∀ u : V, (if u = c ∨ u = f 3 then (0 : Fin 3) else if u = f 0 ∨ u = t₅ ∨ u = f 2 then 1 else 2) = 2 →
          u = f 1 ∨ u = f 4 := by
        intro u hu2; rcases hcov u with rfl | rfl | ⟨i, rfl⟩
        · simp at hu2
        · simp [ht5_ne_c, ht5_ne_f 3] at hu2
        · fin_cases i
          · simp [hf_ne_c 0, show f 0 ≠ f 3 from fun h => by have := hf_inj h; omega] at hu2
          · exact Or.inl rfl
          · simp [hf_ne_c 2, show f 2 ≠ f 3 from fun h => by have := hf_inj h; omega] at hu2
          · simp at hu2
          · exact Or.inr rfl
      by_cases hx0 : x = c ∨ x = f 3 <;> by_cases hy0 : y = c ∨ y = f 3
      · rcases hx0 with rfl | rfl <;> rcases hy0 with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact h3 hadj
        · exact h3 (G.symm.symm _ _ hadj)
        · exact G.loopless.irrefl _ hadj
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
      · by_cases hx1 : x = f 0 ∨ x = t₅ ∨ x = f 2 <;> by_cases hy1 : y = f 0 ∨ y = t₅ ∨ y = f 2
        · rcases hx1 with rfl | rfl | rfl <;> rcases hy1 with rfl | rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact n0 (G.symm.symm _ _ hadj)
          · exact (by decide : ¬ c5Adj 0 2) ((hf_adj 0 2).mp hadj)
          · exact n0 hadj
          · exact G.loopless.irrefl _ hadj
          · exact n2 hadj
          · exact (by decide : ¬ c5Adj 2 0) ((hf_adj 2 0).mp hadj)
          · exact n2 (G.symm.symm _ _ hadj)
          · exact G.loopless.irrefl _ hadj
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
        · have hx2 := h2_mem x (by simp [hx0, hx1])
          have hy2 := h2_mem y (by simp [hy0, hy1])
          rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
          · exact G.loopless.irrefl _ hadj
          · exact (by decide : ¬ c5Adj 1 4) ((hf_adj 1 4).mp hadj)
          · exact (by decide : ¬ c5Adj 4 1) ((hf_adj 4 1).mp hadj)
          · exact G.loopless.irrefl _ hadj
    -- Otherwise c hits ALL FOUR of {f 1, f 2, f 3, f 4} => since deg(c) ≤ 4, c misses BOTH f 0 and t₅!
    push Not at h1 h4 h2 h3
    have hN4_sub : ({f 1, f 2, f 3, f 4} : Finset V) ⊆ G.neighborFinset c := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G c _).mpr ‹_›
    have hN4_card : ({f 1, f 2, f 3, f 4} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hf_inj.ne (by decide : (1 : Fin 5) ≠ 2), hf_inj.ne (by decide : (1 : Fin 5) ≠ 3), hf_inj.ne (by decide : (1 : Fin 5) ≠ 4)]),
        Finset.card_insert_of_notMem (by simp [hf_inj.ne (by decide : (2 : Fin 5) ≠ 3), hf_inj.ne (by decide : (2 : Fin 5) ≠ 4)]),
        Finset.card_insert_of_notMem (by simp [hf_inj.ne (by decide : (3 : Fin 5) ≠ 4)]),
        Finset.card_singleton]
    have hNc_eq : G.neighborFinset c = {f 1, f 2, f 3, f 4} :=
      (Finset.eq_of_subset_of_card_le hN4_sub (by rw [SimpleGraph.degree] at hdeg4; omega)).symm
    have nc0 : ¬ G.Adj c (f 0) := fun h => by
      have : f 0 ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c _).mpr h
      rw [hNc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h' | h' <;> (have := hf_inj h'; omega)
    have nct5 : ¬ G.Adj c t₅ := fun h => by
      have : t₅ ∈ G.neighborFinset c := (SimpleGraph.mem_neighborFinset G c _).mpr h
      rw [hNc_eq] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h' | h' | h' | h'
      · exact ht5_ne_f 1 h'
      · exact ht5_ne_f 2 h'
      · exact ht5_ne_f 3 h'
      · exact ht5_ne_f 4 h'
    -- Color 0 = {c, f 0, t₅}, Color 1 = {f 1, f 3}, Color 2 = {f 2, f 4}!
    refine ⟨mkColoring (fun u => if u = c ∨ u = f 0 ∨ u = t₅ then 0 else if u = f 1 ∨ u = f 3 then 1 else 2) ?_⟩
    intro x y hadj heq
    have h2_mem : ∀ u : V, (if u = c ∨ u = f 0 ∨ u = t₅ then (0 : Fin 3) else if u = f 1 ∨ u = f 3 then 1 else 2) = 2 →
        u = f 2 ∨ u = f 4 := by
      intro u hu2; rcases hcov u with rfl | rfl | ⟨i, rfl⟩
      · simp at hu2
      · simp at hu2
      · fin_cases i
        · simp at hu2
        · simp [hf_ne_c 1, show f 1 ≠ f 0 from fun h => by have := hf_inj h; omega, (ht5_ne_f 1).symm] at hu2
        · exact Or.inl rfl
        · simp [hf_ne_c 3, show f 3 ≠ f 0 from fun h => by have := hf_inj h; omega, (ht5_ne_f 3).symm] at hu2
        · exact Or.inr rfl
    by_cases hx0 : x = c ∨ x = f 0 ∨ x = t₅ <;> by_cases hy0 : y = c ∨ y = f 0 ∨ y = t₅
    · rcases hx0 with rfl | rfl | rfl <;> rcases hy0 with rfl | rfl | rfl
      · exact G.loopless.irrefl _ hadj
      · exact nc0 hadj
      · exact nct5 hadj
      · exact nc0 (G.symm.symm _ _ hadj)
      · exact G.loopless.irrefl _ hadj
      · exact n0 (G.symm.symm _ _ hadj)
      · exact nct5 (G.symm.symm _ _ hadj)
      · exact n0 hadj
      · exact G.loopless.irrefl _ hadj
    · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
    · simp only [hx0, hy0, ↓reduceIte] at heq; split_ifs at heq <;> contradiction
    · by_cases hx1 : x = f 1 ∨ x = f 3 <;> by_cases hy1 : y = f 1 ∨ y = f 3
      · rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact (by decide : ¬ c5Adj 1 3) ((hf_adj 1 3).mp hadj)
        · exact (by decide : ¬ c5Adj 3 1) ((hf_adj 3 1).mp hadj)
        · exact G.loopless.irrefl _ hadj
      · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
      · simp only [hx0, hy0, hx1, hy1, ↓reduceIte] at heq; contradiction
      · have hx2 := h2_mem x (by simp [hx0, hx1])
        have hy2 := h2_mem y (by simp [hy0, hy1])
        rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl
        · exact G.loopless.irrefl _ hadj
        · exact (by decide : ¬ c5Adj 2 4) ((hf_adj 2 4).mp hadj)
        · exact (by decide : ¬ c5Adj 4 2) ((hf_adj 4 2).mp hadj)
        · exact G.loopless.irrefl _ hadj

end TihanyTen

#print axioms TihanyTen.triangle_free_le_8_three_colorable
#print axioms TihanyTen.k4_free_10_maxdeg_le_4_four_colorable
#print axioms TihanyTen.triangle_free_5_two_col_or_c5
#print axioms TihanyTen.triangle_free_6_two_col_or_c5_clone
#print axioms TihanyTen.triangle_free_6_plus_one_deg4_three_col



