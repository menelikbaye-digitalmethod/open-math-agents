import OMAStatements.S_mo_42187
import Mathlib.Combinatorics.SimpleGraph.Prod

/-!
Every minimiser is edge-minimal because spanning-tree count increases strictly
when an edge is added to a connected graph. The remaining tasks separate
Dirac's prism-free family, the published graph catalogue through order 12,
and the prism-containing graphs of larger order.

For H1, a nonplanar edge-minimal prism-free graph is K_(3,k), k ≥ 3.
Its tree count is k^2 * 3^(k-1). For k ≥ 6 the wheel with k+3 vertices
has at most 3^(k+2) trees by orienting every tree toward the hub.
For k = 3,4,5 the triangular prism or the wheel has 75,320,841 trees.
See Dirac (1963) and Costalonga, Kingan and Kingan, Algorithms 14 (2021), 9.

For H2, external integer computations using the authors' catalogue and the
two omitted prism-free families give the unique minimum at every order 4..12.
For order 11 the planar and nonplanar minima are 3965 and 4334, respectively.
For order 12 the corresponding counts are 6000 and 6720. These computations
are companion evidence and are not used as formal premises of the proof below.
-/

namespace OMA.R_mo_42187_R1
open OMA.S_mo_42187
open SimpleGraph

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), IsThreeConnected G →
    (∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) →
    ¬ IsPlanar G → ¬ HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))) →
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), n ≤ 12 → IsThreeConnected G →
    (∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) →
    ¬ IsPlanar G → HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))) →
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G

def H3 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 13 ≤ n → IsThreeConnected G →
    (∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H) →
    ¬ IsPlanar G → HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2))) →
    ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G

lemma treeCount_lt_of_lt {n : ℕ} {A B : SimpleGraph (Fin n)}
    (h : A < B) (hc : B.Connected) : spanTreeCount A < spanTreeCount B := by
  classical
  have hex : ∃ u v, B.Adj u v ∧ ¬ A.Adj u v := by
    by_contra! hn
    exact h.not_ge (fun _ _ he => hn _ _ he)
  obtain ⟨u,v,hB,hA⟩ := hex
  have hne : u ≠ v := hB.ne
  have hac : (SimpleGraph.edge u v).IsAcyclic := by
    have hr : ¬ (⊥ : SimpleGraph (Fin n)).Reachable u v := by
      simpa [SimpleGraph.reachable_bot] using hne
    simpa using SimpleGraph.IsAcyclic.sup_edge_of_not_reachable hr SimpleGraph.isAcyclic_bot
  have heB : SimpleGraph.edge u v ≤ B := by
    intro a b hab
    rcases ((SimpleGraph.edge_adj ..).mp hab).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hB
    · exact hB.symm
  obtain ⟨T, heT, hTB, ht⟩ := hc.exists_isTree_le_of_le_of_isAcyclic heB hac
  letI : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
  apply Set.ncard_lt_ncard (ht := Set.toFinite _)
  constructor
  · intro S hs
    exact ⟨le_trans hs.1 h.le, hs.2⟩
  · intro hsub
    have hTA : T ≤ A := (hsub (show T ≤ B ∧ T.IsTree from ⟨hTB, ht⟩)).1
    exact hA ((le_trans heT hTA) ((SimpleGraph.edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,hne⟩))

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_42187.main := by
  classical
  intro h1 h2 h3 n G hg hmin
  have hc : G.Connected := by
    apply G.induceUnivIso.connected_iff.mp
    have h0 := hg.2 (∅ : Finset (Fin n)) (by simp)
    have he : ((↑(∅ : Finset (Fin n)) : Set (Fin n))ᶜ) = Set.univ := by ext x; simp
    rw [he] at h0
    exact h0
  have hm : ∀ H : SimpleGraph (Fin n), H < G → ¬ IsThreeConnected H := by
    intro H hlt hh
    exact (treeCount_lt_of_lt hlt hc).not_ge (hmin H hh)
  by_contra hn
  have hw : ∃ J : SimpleGraph (Fin n), IsThreeConnected J ∧ spanTreeCount J < spanTreeCount G := by
    by_cases hp : HasMinor G (SimpleGraph.boxProd (⊤ : SimpleGraph (Fin 3)) (⊤ : SimpleGraph (Fin 2)))
    · by_cases hsmall : n ≤ 12
      · exact h2 n G hsmall hg hm hn hp
      · exact h3 n G (by omega) hg hm hn hp
    · exact h1 n G hg hm hn hp
  obtain ⟨J,hJ,hlt⟩ := hw
  exact hlt.not_ge (hmin J hJ)

end OMA.R_mo_42187_R1
