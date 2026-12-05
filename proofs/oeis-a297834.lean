import OMAStatements.S_oeis_a297834
import Mathlib

/-!
# Kimberling's offset −4 complementary equations

The offset 0 and +1 proofs of @agchua in open-math-agents PRs #33784 and
#34041 use complementary rank counting. Here we prove the corresponding
rank identity for offset −4. When u(j)<v(m)<u(j+1), the merge gives
v(m)=m+j+2. An induction shows that successive v-values differ by one or
two. The two endpoint bounds for u transfer via rank counting to the sharper
interval [8/5,37/10] for v(m)−√2m. Feeding this into the recurrence gives
the invariant interval (−3,1/2] for u(n)−(2+√2)n.

Kimberling's displayed table and the literal equation differ at the third
positive index. Both versions admit increasing complementary pairs and obey
the same two bounds. In the published Mathematica loop, each pass overwrites
three provisional complementary entries. We prove that all reads after the
first exceptional pass see the final values. This identifies exactly which
recurrence produces the displayed table.

Sources:
* Clark Kimberling, https://oeis.org/A297834 and https://oeis.org/A298109
* https://github.com/lefttosolve2/open-math-agents/pull/33784
* https://github.com/lefttosolve2/open-math-agents/pull/34041
-/

namespace Kimberling
open OMA.S_oeis_a297834

private structure State where
  last : ℕ
  previousB : ℕ
  lastB : ℕ
  seen : Finset ℕ

private def stage (tab : Bool) : ℕ → State
  | 0 => ⟨2,3,4,{1,2}⟩
  | n+1 =>
    let s := stage tab n
    let v := s.lastB+(s.lastB-s.previousB)+addend tab n
    let t := insert v s.seen
    ⟨v,s.lastB,s.lastB+(if s.lastB+1 ∈ t then 2 else 1),t⟩

private def a (tab : Bool) : ℕ → ℕ | 0 => 1 | n+1 => (stage tab n).last
private def b (tab : Bool) : ℕ → ℕ | 0 => 3 | n+1 => (stage tab n).lastB

section Construction
variable (tab : Bool)

private theorem prev (n : ℕ) : (stage tab n).previousB = (b tab) n := by cases n <;> rfl

private theorem aNext (n : ℕ) :
    (a tab) (n+2) = (b tab) (n+1) + ((b tab) (n+1)-(b tab) n) + addend tab n := by
  change _ = (stage tab n).lastB + ((stage tab n).lastB-(b tab) n) + addend tab n
  rw [← (prev tab)]; rfl

private theorem seen_iff (n x : ℕ) :
    x ∈ (stage tab n).seen ↔ ∃ i ≤ n+1, (a tab) i=x := by
  induction n with
  | zero =>
    change x ∈ ({1,2}:Finset ℕ) ↔ _
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl); exact ⟨0,by decide,rfl⟩; exact ⟨1,by decide,rfl⟩
    · rintro ⟨i,hi,he⟩
      interval_cases i <;> simp_all [a,stage]
  | succ n ih =>
    change x ∈ insert ((a tab) (n+2)) (stage tab n).seen ↔ _
    rw [Finset.mem_insert, ih]
    constructor
    · rintro (rfl|⟨i,hi,he⟩)
      · exact ⟨n+2,by omega,rfl⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨i,hi,he⟩
      by_cases hi' : i=n+2
      · exact Or.inl (hi' ▸ he).symm
      · exact Or.inr ⟨i,by omega,he⟩

private theorem bStep (n : ℕ) : (b tab) (n+2) = (b tab) (n+1) +
    (if (b tab) (n+1)+1 ∈ (stage tab (n+1)).seen then 2 else 1) := rfl

private theorem gapsB (n : ℕ) : (b tab) n < (b tab) (n+1) ∧ (b tab) (n+1) ≤ (b tab) n+2 := by
  cases n with
  | zero => cases tab <;> decide
  | succ n => rw [(bStep tab)]; split <;> omega

private theorem ma : StrictMono (a tab) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rcases n with _ | n
  · cases tab <;> decide
  rcases n with _ | n
  · cases tab <;> decide
  rcases n with _|n
  · cases tab <;> decide
  rcases n with _|n
  · cases tab <;> decide
  have g1 := (gapsB tab) (n+2)
  have g2 := (gapsB tab) (n+3)
  have h0 := (aNext tab) (n+2)
  have h1 := (aNext tab) (n+3)
  simp [addend,Nat.add_assoc] at h0 h1
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem spaceA (n : ℕ) : (a tab) (n+1)+2 ≤ (a tab) (n+2) := by
  rcases n with _|n
  · cases tab <;> decide
  rcases n with _|n
  · cases tab <;> decide
  rcases n with _|n
  · cases tab <;> decide
  have g1 := (gapsB tab) (n+2)
  have g2 := (gapsB tab) (n+3)
  have h0 := (aNext tab) (n+2)
  have h1 := (aNext tab) (n+3)
  simp [addend,Nat.add_assoc] at h0 h1
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

private theorem no_adj {x : ℕ} (hx : 3 ≤ x) (hA : x ∈ Set.range (a tab)) :
    x+1 ∉ Set.range (a tab) := by
  rintro ⟨j,hj⟩
  obtain ⟨i,hi⟩ := hA
  have hij : i<j := (ma tab).lt_iff_lt.mp (by omega)
  have hg : (a tab) (i+1) ≤ (a tab) j := (ma tab).monotone (by omega)
  rcases i with _ | i
  · have : (a tab) 0=1 := rfl; omega
  · have hh := (spaceA tab) i; simp only [Nat.add_assoc, Nat.reduceAdd] at hg; omega

private theorem cut (n x : ℕ) (hx : 0 < x) (hb : x ≤ (b tab) (n+1)) :
    (∃ j ≤ n+1, (b tab) j=x) ↔ x ∉ (stage tab n).seen := by
  induction n with
  | zero =>
    change x ≤ 4 at hb
    constructor
    · rintro ⟨i,hi,rfl⟩
      interval_cases i <;> cases tab <;> decide
    · intro h
      change x ∉ ({1,2}:Finset ℕ) at h
      have h12 : x≠1 ∧ x≠2 := by simpa using h
      rcases (show x=3 ∨ x=4 by omega) with rfl|rfl
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
  | succ n ih =>
    change x ≤ (b tab) (n+2) at hb
    have hn := (aNext tab) n
    have g := (gapsB tab) n
    have g' := (gapsB tab) (n+1)
    have high : (b tab) (n+1) < (a tab) (n+2) := by omega
    have mb : StrictMono (b tab) := strictMono_nat_of_lt_succ fun i => ((gapsB tab) i).1
    by_cases hlow : x ≤ (b tab) (n+1)
    · have hm : (∃ j ≤ n+2, (b tab) j=x) ↔ ∃ j ≤ n+1, (b tab) j=x := by
        constructor
        · rintro ⟨j,hj,he⟩
          exact ⟨j, mb.le_iff_le.mp (by omega), he⟩
        · rintro ⟨j,hj,he⟩; exact ⟨j,by omega,he⟩
      rw [hm,ih hlow]
      change _ ↔ x ∉ insert ((a tab) (n+2)) (stage tab n).seen
      simp [show x ≠ (a tab) (n+2) by omega]
    · have hu : (∃ j ≤ n+2, (b tab) j=x) ↔ (b tab) (n+2)=x := by
        constructor
        · rintro ⟨j,hj,he⟩
          have : n+1 < j := mb.lt_iff_lt.mp (by omega)
          have : j=n+2 := by omega
          simpa [this] using he
        · exact fun h => ⟨_,by omega,h⟩
      rw [hu]
      have hstep := (bStep tab) n
      have hB : 3 ≤ (b tab) (n+1) := by
        have z := mb.monotone (show 0≤n+1 by omega); exact z
      by_cases hm : (b tab) (n+1)+1 ∈ (stage tab (n+1)).seen
      · rw [if_pos hm] at hstep
        rcases (show x=(b tab) (n+1)+1 ∨ x=(b tab) (n+1)+2 by omega) with rfl|rfl
        · simp [hm]; omega
        · have hnseen : (b tab) (n+1)+2 ∉ (stage tab (n+1)).seen := by
            obtain ⟨j,_,hj⟩ := ((seen_iff tab) _ _).mp hm
            intro hmem
            obtain ⟨i,_,hi⟩ := ((seen_iff tab) _ _).mp hmem
            exact (no_adj tab) (by omega) ⟨j,hj⟩ ⟨i,hi⟩
          simp [hnseen,hstep]
      · rw [if_neg hm] at hstep
        have he : x=(b tab) (n+1)+1 := by omega
        simp [he,hm,hstep]

private theorem built : Pair tab (a tab) (b tab) where
  a0 := rfl
  a1 := rfl
  b0 := rfl
  b1 := rfl
  monoA := (ma tab)
  monoB := strictMono_nat_of_lt_succ fun n => ((gapsB tab) n).1
  partition := by
    intro x hx
    have mb : StrictMono (b tab) := strictMono_nat_of_lt_succ fun n => ((gapsB tab) n).1
    have hsub (f : ℕ → ℕ) (hf : StrictMono f) :
        (x ∈ Set.range f) ↔ ∃ i ≤ x+1, f i=x := by
      constructor
      · rintro ⟨i,rfl⟩
        exact ⟨i,by have hv : i ≤ f i := hf.id_le i; omega,rfl⟩
      · exact fun ⟨i,_,hi⟩ => ⟨i,hi⟩
    rw [hsub (b tab) mb, (cut tab) _ _ hx (by have hv : x+1 ≤ (b tab) (x+1) := mb.id_le (x+1); omega), (seen_iff tab), ← hsub (a tab) (ma tab)]
  recurrence := by
    intro n; have := (aNext tab) n; have := (gapsB tab) n; omega

end Construction

private theorem apart {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) (i j : ℕ) : u i ≠ v j := by
  have ht : 3 ≤ v j := by simpa [h.b0] using h.monoB.monotone (Nat.zero_le j)
  exact fun eq => ((h.partition _ (by omega)).mp ⟨j,rfl⟩) ⟨i,eq⟩

private theorem early {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) :
    u 2=5 ∧ 6≤v 2 ∧ 8≤u 3 := by
  have h2 := h.recurrence 0
  norm_num [h.b0,h.b1,addend] at h2
  have hdis := apart h 2 2
  have hm := h.monoB (show 1<2 by decide)
  rw [h.b1] at hm
  have h3 := h.recurrence 1
  norm_num [h.b1,addend] at h3
  omega

private theorem addend_grows (tab : Bool) {i : ℕ} (hi : 1 ≤ i) :
    addend tab i+2 ≤ addend tab (i+1) := by
  cases tab <;> simp [addend] <;> (try split_ifs) <;> omega

private theorem jumps {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) (m : ℕ) : v (m+1) ≤ v m+2 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_contra! hlarge
    have mid (x : ℕ) (hx : v m < x) (hy : x < v (m+1)) : x ∈ Set.range u := by
      by_contra hn
      obtain ⟨j,hj⟩ := (h.partition x (by omega)).mpr hn
      have ha := h.monoB.lt_iff_lt.mp (show v m < v j by omega)
      have hb := h.monoB.lt_iff_lt.mp (show v j < v (m+1) by omega)
      omega
    obtain ⟨i,hi⟩ := mid (v m+1) (by omega) (by omega)
    obtain ⟨j,hj⟩ := mid (v m+2) (by omega) (by omega)
    have hij : i < j := h.monoA.lt_iff_lt.mp (by omega)
    have h0 := h.recurrence m
    have vb := h.monoB (show m < m+1 by omega)
    have hiM : i < m+2 := h.monoA.lt_iff_lt.mp (by omega)
    have hmin : 3 ≤ v m := by simpa [h.b0] using h.monoB.monotone (Nat.zero_le m)
    rcases i with _ | i
    · rw [h.a0] at hi; omega
    rcases i with _ | i
    · rw [h.a1] at hi; omega
    rcases i with _|i
    · obtain ⟨h2,_,h3⟩ := early h
      have hj3 : 3 ≤ j := by omega
      have h3j := h.monoA.monotone hj3
      change u 2 = v m+1 at hi
      omega
    have hf := ih (i+1) (by omega)
    have hex := addend_grows tab (i := i+1) (by omega)
    have hg := h.monoB (show i+2 < i+3 by omega)
    have hre := h.recurrence (i+1)
    have hre' := h.recurrence (i+2)
    have hsep := h.monoA.monotone (show i+4 ≤ j by omega)
    simp only [Nat.add_assoc, Nat.reduceAdd] at *
    omega

private theorem rank_cut {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) (m : ℕ) :
    ∃ j : ℕ, u j < v m ∧ v m < u (j+1) ∧ v m=m+j+2 := by
  induction m with
  | zero =>
    have h2 := h.recurrence 0
    rw [h.b0,h.b1] at h2
    refine ⟨1,by rw [h.a1,h.b0]; decide,?_,by rw [h.b0]⟩
    rw [h.b0]; norm_num [addend] at h2 ⊢; omega
  | succ m ih =>
    obtain ⟨j,hlo,hhi,hjk⟩ := ih
    have jmp := jumps h m
    have vg := h.monoB (show m < m+1 by omega)
    by_cases lone : v (m+1)=v m+1
    · refine ⟨j,by omega,?_,by omega⟩
      have hn := apart h (j+1) (m+1); omega
    · have hgap : v (m+1)=v m+2 := by omega
      have hmissing : v m+1 ∉ Set.range v := by
        rintro ⟨k,hk⟩
        have ha := h.monoB.lt_iff_lt.mp (show v m < v k by omega)
        have hb := h.monoB.lt_iff_lt.mp (show v k < v (m+1) by omega)
        omega
      have hin : v m+1 ∈ Set.range u := by
        by_contra hn
        exact hmissing ((h.partition _ (by omega)).mpr hn)
      obtain ⟨i,hi⟩ := hin
      have hjlt : j < i := h.monoA.lt_iff_lt.mp (by omega)
      have hg := h.monoA.monotone (show j+1 ≤ i by omega)
      have hg' := h.monoA (show j+1 < j+1+1 by omega)
      have hn := apart h (j+1+1) (m+1)
      exact ⟨j+1,by omega,by omega,by omega⟩

private theorem seeds {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) :
    v 2=6 ∧ v 3=7 ∧ v 5≤10 ∧ u 2=5 ∧ 8≤u 3 ∧ u 3≤10 ∧ u 4=12 ∧ 15≤u 5 ∧ u 5≤17 := by
  obtain ⟨u2,vl,u3lo⟩ := early h
  have hb1 := h.b1
  have g1 : v 2 ≤ v 1+2 := jumps h 1
  have v2 : v 2=6 := by omega
  have not7 : 7 ∉ Set.range u := by
    rintro ⟨k,hk⟩
    have hk1 := h.monoA.lt_iff_lt.mp (show u 2 < u k by omega)
    have hk2 := h.monoA.lt_iff_lt.mp (show u k < u 3 by omega)
    omega
  obtain ⟨k,hk⟩ := (h.partition 7 (by decide)).mpr not7
  have hk1 := h.monoB.lt_iff_lt.mp (show v 2 < v k by omega)
  have hk2 := h.monoB.monotone (show 3 ≤ k by omega)
  have v3 : v 3=7 := by have := h.monoB (show 2<3 by decide); omega
  have u3 := h.recurrence 1
  have u4 := h.recurrence 2
  have u5 := h.recurrence 3
  have g3 : v 4 ≤ v 3+2 := jumps h 3
  have g4 : v 5 ≤ v 4+2 := jumps h 4
  have g3' := h.monoB (show 3<4 by decide)
  have u4v : u 4=12 := by norm_num [addend,v2,v3] at u4; omega
  obtain ⟨j,hj,_,hindex⟩ := rank_cut h 5
  have v5 : v 5 ≤ 10 := by
    by_contra! h0
    have hj4 : j=4 := by omega
    rw [hj4,u4v] at hj
    omega
  norm_num [addend,hb1,v2,v3] at u3 u5
  refine ⟨v2,v3,v5,u2,u3lo,?_,u4v,?_,?_⟩
  · cases tab <;> simp_all
  · omega
  · omega

private theorem b_le {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) {m : ℕ} (hm : 5 ≤ m) :
    v m ≤ 2*m := by
  induction m, hm using Nat.le_induction with
  | base => exact (seeds h).2.2.1
  | succ k hk ih => have := jumps h k; omega

private theorem third {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) :
    u 3 = if tab then 8 else 10 := by
  have hrec := h.recurrence 1
  have v2 := (seeds h).1
  cases tab <;> norm_num [addend,h.b1,v2] at hrec ⊢ <;> omega

private theorem cut_mono {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) :
    Monotone (cutoff u) := by
  apply monotone_nat_of_le_succ
  intro j
  have hm := h.monoA (show j < j+1 by omega)
  simp only [cutoff]
  omega

private theorem in_cut {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) (j k : ℕ)
    (hlo : cutoff u j ≤ k) (hhi : k < cutoff u (j+1)) : v k=j+k+2 := by
  obtain ⟨i,hi,hi',he⟩ := rank_cut h k
  have lo : cutoff u i ≤ k := by unfold cutoff; omega
  have up : k < cutoff u (i+1) := by unfold cutoff; omega
  have eq : i=j := by
    rcases lt_trichotomy i j with hlt|rfl|hlt
    · have hh := cut_mono h (show i+1 ≤ j by omega); omega
    · rfl
    · have hh := cut_mono h (show j+1 ≤ i by omega); omega
  omega

private theorem stable {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) (j k : ℕ)
    (hk : k < cutoff u (j+1)) : buffer u j k = v k := by
  induction j with
  | zero => simp [cutoff,h.a1] at hk
  | succ j ih =>
    change k < cutoff u (j+2) at hk
    rw [buffer]
    by_cases hlo : cutoff u (j+1) ≤ k
    · rw [if_pos ⟨hlo,by omega⟩]
      exact (in_cut h (j+1) k hlo hk).symm
    · rw [if_neg (fun ht => hlo ht.1)]
      exact ih (by omega)

private theorem ahead {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v)
    {j : ℕ} (hj : 3 ≤ j) : 2*j+1 < u j := by
  obtain ⟨j,rfl⟩ : ∃ i, j=i+2 := ⟨j-2,by omega⟩
  rcases j with _|j
  · omega
  rcases j with _|j
  · have hh := (early h).2.2; change 7 < u 3; omega
  have hr := h.recurrence (j+2)
  have vv := h.monoB (show j+2 < j+3 by omega)
  have hw := h.monoB.monotone (show 2 ≤ j+2 by omega)
  have hv := (early h).2.1
  simp [addend,Nat.add_assoc] at hr
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

private theorem buffer_reads {u v : ℕ → ℕ} (h : Pair true u v) (n : ℕ) :
    u (n+2) + buffer u n n = 2*buffer u n (n+1) + 2*n := by
  rcases n with _|n
  · have hr := h.recurrence 0
    simpa [buffer,addend,h.b0,h.b1] using hr
  rcases n with _|n
  · have h3 : u 3=8 := third h
    have h2 := (early h).1
    norm_num [buffer,cutoff,h.a1,h2,h3]
  have hi := ahead h (j := n+3) (by omega)
  have hc : n+3 < cutoff u (n+3) := by unfold cutoff; omega
  change u (n+2+2) + buffer u (n+2) (n+2) = 2*buffer u (n+2) (n+3) + 2*(n+2)
  have hp : cutoff u (n+2+1) = cutoff u (n+3) := rfl
  rw [stable h (n+2) (n+2) (by omega),stable h (n+2) (n+3) (by omega)]
  simpa [addend] using h.recurrence (n+2)

private theorem buffer_agree {u w : ℕ → ℕ} {n : ℕ} (he : ∀ i ≤ n+1, u i=w i) (k : ℕ) :
    buffer u n k = buffer w n k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : cutoff u (n+1) = cutoff w (n+1) := by simp [cutoff,he (n+1) (by omega)]
    have h2 : cutoff u (n+2) = cutoff w (n+2) := by simp [cutoff,he (n+2) (by omega)]
    simp only [buffer,h1,h2,ih (fun i hi => he i (by omega))]

private theorem unique_generated {u w : ℕ → ℕ} (g : Generated u) (h : Generated w) : u=w := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|n
    · rw [g.1,h.1]
    rcases n with _|n
    · rw [g.2.1,h.2.1]
    have he : ∀ i ≤ n+1, u i = w i := fun i hi => ih i (by omega)
    have hr := g.2.2 n
    rw [buffer_agree he n,buffer_agree he (n+1)] at hr
    have hr' := h.2.2 n
    change u (n+2) = w (n+2)
    omega


private noncomputable abbrev β : ℝ := Real.sqrt 2

private theorem β_bounds : 141/100 < β ∧ β < 142/100 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hh := Real.sqrt_nonneg 2
  change 141/100 < Real.sqrt 2 ∧ Real.sqrt 2 < 142/100
  constructor <;> nlinarith

private theorem transfer {u v : ℕ → ℕ} {m j : ℕ}
    (hl : u j < v m) (hu : v m < u (j+1)) (hr : v m=m+j+2)
    (hlo : -3 < (u j:ℝ) - (2+β)*j)
    (hhi : (u (j+1):ℝ) - (2+β)*(j+1:ℕ) ≤ 1/2) :
    8/5 ≤ (v m:ℝ)-β*m ∧ (v m:ℝ)-β*m ≤ 37/10 := by
  have eq : (v m:ℝ) = (m:ℝ)+j+2 := by exact_mod_cast hr
  have lu : (u j:ℝ)+1 ≤ (v m:ℝ) := by exact_mod_cast hl
  have uu : (v m:ℝ)+1 ≤ (u (j+1):ℝ) := by exact_mod_cast hu
  push_cast at hhi
  have hjhi : (1+β)*(j:ℝ) ≤ (m:ℝ)+4 := by linarith
  have hjlo : (m:ℝ)+1/2-β ≤ (1+β)*(j:ℝ) := by linarith
  have bb := β_bounds
  have hsq : β^2=2 := Real.sq_sqrt (by norm_num)
  have mult : (1+β)*(j:ℝ)*(β-1)=(j:ℝ) := by
    calc
      _ = (β^2-1)*(j:ℝ) := by ring
      _ = _ := by rw [hsq]; ring
  have hU := mul_le_mul_of_nonneg_right hjhi (show 0 ≤ β-1 by linarith)
  have hL := mul_le_mul_of_nonneg_right hjlo (show 0 ≤ β-1 by linarith)
  rw [mult] at hU hL
  constructor <;> nlinarith

private theorem aBound {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) (n : ℕ) (hn : 1 ≤ n) :
    -3 < (u n:ℝ)-(2+β)*n ∧ (u n:ℝ)-(2+β)*n ≤ 1/2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n ≤ 5
    · obtain ⟨_,_,_,h2,h3lo,h3hi,h4,h5lo,h5hi⟩ := seeds h
      have bb := β_bounds
      have v3lo : (8:ℝ) ≤ u 3 := by exact_mod_cast h3lo
      have v3hi : (u 3:ℝ) ≤ 10 := by exact_mod_cast h3hi
      have v5lo : (15:ℝ) ≤ u 5 := by exact_mod_cast h5lo
      have v5hi : (u 5:ℝ) ≤ 17 := by exact_mod_cast h5hi
      interval_cases n <;> (try simp only [h.a1,h2,h4]) <;> push_cast <;>
        constructor <;> linarith
    · obtain ⟨t,rfl⟩ : ∃ t,n=t+2 := ⟨n-2,by omega⟩
      obtain ⟨j,hl,hu,hr⟩ := rank_cut h (t+1)
      have hbj := b_le h (m := t+1) (by omega)
      have hj : 1 ≤ j := by
        by_contra! hj
        have he : j=0 := by omega
        rw [he] at hu
        norm_num [h.a1] at hu
        have ha1 := h.a1
        have hv : 3 ≤ v (t+1) := by simpa [h.b0] using h.monoB.monotone (Nat.zero_le (t+1))
        omega
      have hbl := transfer hl hu hr (ih j (by omega) hj).1
        (ih (j+1) (by omega) (by omega)).2
      have hrec := h.recurrence t
      simp [addend,show t≠1 by omega] at hrec
      have hg := jumps h t
      have hg' := h.monoB (show t < t+1 by omega)
      have er : (u (t+2):ℝ) + (v t:ℝ) = 2*(v (t+1):ℝ) + 2*(t:ℝ) := by exact_mod_cast hrec
      have g1 : (v t:ℝ)+1 ≤ (v (t+1):ℝ) := by exact_mod_cast hg'
      have g2 : (v (t+1):ℝ) ≤ (v t:ℝ)+2 := by exact_mod_cast hg
      push_cast at hbl ⊢
      have bb := β_bounds
      constructor <;> linarith

private theorem bBound {tab : Bool} {u v : ℕ → ℕ} (h : Pair tab u v) (n : ℕ) :
    3/2 < (v n:ℝ)-β*n ∧ (v n:ℝ)-β*n < 4 := by
  obtain ⟨j,hl,hu,hr⟩ := rank_cut h n
  have hj : 1 ≤ j := by
    by_contra! hj
    have he : j=0 := by omega
    rw [he] at hu
    norm_num [h.a1] at hu
    have ha1 := h.a1
    have hv : 3 ≤ v n := by simpa [h.b0] using h.monoB.monotone (Nat.zero_le n)
    omega
  have ht := transfer hl hu hr (aBound h j hj).1 (aBound h (j+1) (by omega)).2
  constructor <;> linarith

theorem result : type_of% @OMA.S_oeis_a297834.main := by
  refine ⟨fun tab => ⟨a tab,b tab,built tab⟩,?_⟩
  intro tab u v h
  refine ⟨third h,fun ht => ?_,?_⟩
  · subst tab
    have hg : Generated u := ⟨h.a0,h.a1,buffer_reads h⟩
    exact ⟨hg,fun _ hw => unique_generated hw hg⟩
  intro n hn
  obtain ⟨hl,hu⟩ := aBound h n hn
  refine ⟨⟨hl,?_⟩, bBound h n⟩
  change (u n:ℝ)-(2+β)*n ≤ 1
  linarith

end Kimberling

theorem OMA.solution : type_of% @OMA.S_oeis_a297834.main := Kimberling.result
