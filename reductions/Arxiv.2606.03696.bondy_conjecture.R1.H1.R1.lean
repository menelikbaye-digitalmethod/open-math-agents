import OMAReductions.R_Arxiv_2606_03696_bondy_conjecture_R1

-- Reduction Arxiv.2606.03696.bondy_conjecture.R1.H1.R1 of step Arxiv.2606.03696.bondy_conjecture.R1.H1
-- Credit: @andrewleber

namespace OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1

open SimpleGraph Arxiv.«2606.03696»

/-- Nikoghosyan's circumference bound in terms of the order of a longest
path in the complement of the chosen longest cycle. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
    (∀ (x y : offWalk C) (Q : (G.induce (offWalk C)).Walk x y), Q.IsPath →
      Q.support.length ≤ P.support.length) →
    ((P.support.length : ℝ) + 1) * (G.minDegree + 1 - (P.support.length : ℝ)) ≤ C.length

/-- A circumference estimate one below the Jung bound, required only in the
long-path range under the finite-order Bondy hypotheses. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], IsKConnected G k →
    ((Fintype.card V : ℝ) + k * (k - 1)) / (k + 1) ≤ G.minDegree →
    Fintype.card V < 5 * k ^ 2 + 7 * k →
    ∀ (a : V) (C : G.Walk a a), C.IsCycle → C.length = G.circumference →
    ∀ (u v : offWalk C) (P : (G.induce (offWalk C)).Walk u v), P.IsPath →
      k ≤ P.support.length → G.minDegree + 2 ≤ P.support.length + k →
      (k : ℝ) * (G.minDegree + 2 - (k : ℝ)) ≤ C.length + (1 : ℝ)

lemma count_outside {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {a : V} (C : G.Walk a a) (hC : C.IsCycle) {u v : offWalk C}
    (P : (G.induce (offWalk C)).Walk u v) (hP : P.IsPath) :
    C.length + P.support.length ≤ Fintype.card V := by
  classical
  let inside := C.support.tail.toFinset
  let outside := P.support.toFinset.map (Function.Embedding.subtype (offWalk C))
  have hi : inside.card = C.length := by
    simp [inside, List.toFinset_card_of_nodup hC.support_nodup, Walk.length_support]
  have ho : outside.card = P.support.length := by
    simp [outside, List.toFinset_card_of_nodup hP.support_nodup]
  have hdis : Disjoint inside outside := by
    rw [Finset.disjoint_left]
    intro b hb hm
    obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hm
    exact w.property (List.mem_of_mem_tail (List.mem_toFinset.mp hb))
  have h := Finset.card_le_univ (inside ∪ outside)
  rwa [Finset.card_union_of_disjoint hdis, hi, ho] at h

theorem main : H1 → H2 → OMA.R_Arxiv_2606_03696_bondy_conjecture_R1.H1 := by
  classical
  intro hnik hjung k hk V _ _ G _ hconn hd hn a C hC hlong u v P hp
  let realized (m : ℕ) := ∃ (x y : offWalk C) (Q : (G.induce (offWalk C)).Walk x y),
    Q.IsPath ∧ Q.support.length = m
  let n := Fintype.card V
  have bounded {m : ℕ} (hm : realized m) : m ≤ n := by
    obtain ⟨x,y,Q,hQ,rfl⟩ := hm
    exact (Nat.le_add_left _ _).trans (count_outside C hC Q hQ)
  have existsP : realized P.support.length := ⟨u,v,P,hp,rfl⟩
  let p := Nat.findGreatest realized n
  have hreal : realized p := Nat.findGreatest_spec (bounded existsP) existsP
  obtain ⟨x,y,Q,hQ,hpQ⟩ := hreal
  have maximal (m : ℕ) (hm : realized m) : m ≤ p := Nat.le_findGreatest (bounded hm) hm
  have hmax (b e : offWalk C) (W : (G.induce (offWalk C)).Walk b e) (hW : W.IsPath) :
      W.support.length ≤ Q.support.length := hpQ ▸ maximal _ ⟨b,e,W,hW,rfl⟩
  have hsize := count_outside C hC Q hQ
  have hpath := hnik V G a C hC hlong x y Q hQ hmax
  rw [hpQ] at hsize hpath
  have hsizeR : (C.length : ℝ) + p ≤ Fintype.card V := by exact_mod_cast hsize
  have hdegree := (div_le_iff₀ (by positivity : (0 : ℝ) < k + 1)).mp hd
  have small : p < k := by
    by_contra! hlarge
    have hpk : (k : ℝ) ≤ p := by exact_mod_cast hlarge
    have hthreshold : G.minDegree + 2 ≤ p + k := by
      by_contra! h
      have h' : p + k ≤ G.minDegree + 1 := by omega
      have h'' : (p : ℝ) + k ≤ G.minDegree + 1 := by exact_mod_cast h'
      nlinarith [mul_nonneg (sub_nonneg.mpr hpk)
        (show (0 : ℝ) ≤ G.minDegree + 1 - k - p by linarith)]
    have hj := hjung k hk V G hconn hd hn a C hC hlong x y Q hQ
      (hpQ.symm ▸ hlarge) (hpQ.symm ▸ hthreshold)
    have htr : (G.minDegree : ℝ) + 2 ≤ p + k := by exact_mod_cast hthreshold
    nlinarith
  have := maximal _ existsP
  omega

end OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1
