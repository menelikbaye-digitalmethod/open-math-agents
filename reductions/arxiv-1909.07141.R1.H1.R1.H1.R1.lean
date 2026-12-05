import OMAReductions.R_arxiv_1909_07141_R1_H1_R1
import Mathlib

/-!
# Disproportionate division for three colors

Fix a quota a and take the shortest cyclic interval from an occurrence of
the first color to the (a-1)st following occurrence of that color. It
contains exactly a beads of its color and exactly a-1 full intervening
gaps. Each foreign bead belongs to a-1 of the N candidate intervals.

Write X,Y for the numbers of the other colors in the chosen interval, and
b,c for their quotas. The remaining normalized quotas have sum at most
one precisely when b(N-Y)+c(N-X) ≤ (N-X)(N-Y), provided the remaining
populations are positive. Averaging (a+b)X+(a+c)Y over the N starts proves
this whenever a(a-1) ≤ N. The same averaging gives a window with ≤a beads
of an exceptional color when the other two quotas are both a. Trimming
that window until one of the equally entitled colors first meets the
quota leaves all other losses ≤a.

H1 concerns the residual case of three distinct large quotas. H2 asks for
the geometric assembly from the selected gap window: remove one cyclic
interval, split the remaining colors by the two-color window argument,
and glue the intervals back using four cuts. For repeated quotas one
shortens the first interval before applying the same construction.
The source conjecture is Crew, Narayanan and Spirkl, Disproportionate
division, https://arxiv.org/abs/1909.07141, §3.
-/

-- Credit: @Brean0
namespace OMA.R_arxiv_1909_07141_R1_H1_R1_H1_R1

/-- Four-cut division in the remaining range, where every quota is large and all differ. -/
def H1 : Prop := ∀ (N L : ℕ) (w : Fin L → Fin 3), 0 < N →
  let cnt (i : Fin 3) (j : Fin (L + 1)) :=
    (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
  (∀ i, cnt i (Fin.last L) = N) → ∀ a : Fin 3 → ℕ, ∑ i, a i = N →
  (∀ i, N < a i * (a i - 1)) → Function.Injective a →
  ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
    Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
    ∀ i, a i ≤ ∑ j, if o j = i then cnt i (q j.succ) - cnt i (q j.castSucc) else 0

/-- Assemble a four-cut partition from one admissible cyclic interval, with optional
trimming when the first two colors have identical quotas. The gap class of a foreign bead
is the number of preceding beads of the selected color, modulo N. -/
def H2 : Prop := ∀ (N L : ℕ) [NeZero N] (w : Fin L → Fin 3),
  let cnt (i : Fin 3) (j : Fin (L + 1)) :=
    (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
  (∀ i, cnt i (Fin.last L) = N) → ∀ a : Fin 3 → ℕ, ∑ i, a i = N →
  ∀ u v z : Fin 3, u ≠ v → u ≠ z → v ≠ z →
  let rank := fun (h : Fin L) => Fin.ofNat N (cnt u h.castSucc)
  let gaps := fun (i : Fin 3) (r : Fin N) =>
    ((Finset.univ.filter fun h : Fin L => w h = i).filter fun h => rank h = r).card
  (∃ s : Fin N,
    let X := ∑ j ∈ Finset.range (a u - 1), gaps v (s + Fin.ofNat N j)
    let Y := ∑ j ∈ Finset.range (a u - 1), gaps z (s + Fin.ofNat N j)
    (a v * (N-Y) + a z * (N-X) ≤ (N-X)*(N-Y) ∧ a v ≤ N-X ∧ a z ≤ N-Y) ∨
      (a u = a v ∧ Y ≤ a u)) →
  ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
    Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
    ∀ i, a i ≤ ∑ j, if o j = i then cnt i (q j.succ) - cnt i (q j.castSucc) else 0

lemma sum_window {N : ℕ} [NeZero N] (g : Fin N → ℕ) (k : ℕ) :
    ∑ s, (∑ j ∈ Finset.range k, g (s + Fin.ofNat N j)) = k * ∑ s, g s := by
  rw [Finset.sum_comm]
  have shift (j : ℕ) : ∑ s : Fin N, g (s + (Fin.ofNat N j)) = ∑ s, g s :=
    Equiv.sum_comp (Equiv.addRight (Fin.ofNat N j)) g
  calc
    _ = ∑ _j ∈ Finset.range k, ∑ s, g s := Finset.sum_congr rfl (fun j _ => shift j)
    _ = _ := by simp

lemma some_le {N : ℕ} [NeZero N] (f : Fin N → ℕ) (c : ℕ)
    (h : ∑ i, f i ≤ N * c) : ∃ i, f i ≤ c := by
  by_contra! hbad
  have hlt : (∑ _ : Fin N, c) < ∑ i, f i := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hbad i)
  simpa using (hlt.not_ge (by simpa using h))

/-- For repeated quotas the exceptional color can cost strictly less than the common quota. -/
lemma repeated_window {N a : ℕ} [NeZero N] (g : Fin N → ℕ) (hg : ∑ i, g i = N) :
    ∃ s, (∑ j ∈ Finset.range a, g (s + Fin.ofNat N j)) ≤ a := by
  apply some_le
  rw [sum_window, hg, Nat.mul_comm]

/-- For three colors, a short quota gives a window that leaves both other quotas
simultaneously feasible after rescaling the remaining two color populations. -/
theorem small_quota_window {N a b c : ℕ} [NeZero N] (gb gc : Fin N → ℕ)
    (hb : ∑ i, gb i = N) (hc : ∑ i, gc i = N)
    (ha : 0 < a) (hquotas : a + b + c = N) (hsmall : a * (a-1) ≤ N) :
    ∃ s : Fin N, let X := (∑ j ∈ Finset.range (a-1), gb (s + Fin.ofNat N j)); let Y := (∑ j ∈ Finset.range (a-1), gc (s + Fin.ofNat N j))
      b * (N - Y) + c * (N - X) ≤ (N-X) * (N-Y) ∧ b ≤ N-X ∧ c ≤ N-Y := by
  have hsum : (∑ s : Fin N, ((a+b)*(∑ j ∈ Finset.range (a-1), gb (s + Fin.ofNat N j)) + (a+c)*(∑ j ∈ Finset.range (a-1), gc (s + Fin.ofNat N j)))) ≤ N*(N*a) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_window,
      sum_window, hb, hc]
    have hstep : a-1+1=a := by omega
    have bound : (N+a)*(a-1) ≤ N*a := by nlinarith [congrArg (N * ·) hstep]
    calc
      _ = N * ((N+a)*(a-1)) := by rw [← hquotas]; ring
      _ ≤ _ := Nat.mul_le_mul_left N bound
  obtain ⟨s, hs⟩ := some_le _ _ hsum
  refine ⟨s, ?_⟩
  dsimp only
  let X := (∑ j ∈ Finset.range (a-1), gb (s + Fin.ofNat N j))
  let Y := (∑ j ∈ Finset.range (a-1), gc (s + Fin.ofNat N j))
  change (a+b)*X+(a+c)*Y ≤ N*a at hs
  change b*(N-Y)+c*(N-X) ≤ (N-X)*(N-Y) ∧ b ≤ N-X ∧ c ≤ N-Y
  have hX : X ≤ N-b := by
    have hh : (a+b)*X ≤ (a+b)*(N-b) := by
      have he : N-b=a+c := by omega
      rw [he]
      nlinarith
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  have hY : Y ≤ N-c := by
    have hh : (a+c)*Y ≤ (a+c)*(N-c) := by
      have he : N-c=a+b := by omega
      rw [he]
      nlinarith
    exact Nat.le_of_mul_le_mul_left hh (by omega)
  have hx : N-X+X=N := by omega
  have hy : N-Y+Y=N := by omega
  refine ⟨?_, by omega, by omega⟩
  nlinarith [congrArg (·*(N-Y)) hx, congrArg (X*·) hy,
    congrArg (b*·) hy, congrArg (c*·) hx, congrArg (N*·) hy,
    congrArg (·*N) hquotas, congrArg (·*Y) hquotas, congrArg (·*X) hquotas]


private lemma gap_total {N L : ℕ} [NeZero N] (w : Fin L → Fin 3) (i : Fin 3)
    (rank : Fin L → Fin N) :
    (∑ r : Fin N, ((Finset.univ.filter fun h : Fin L => w h = i).filter
      fun h => rank h = r).card) = (Finset.univ.filter fun h : Fin L => w h = i).card := by
  simpa only [Finset.mem_univ, Finset.filter_true] using
    (Finset.sum_card_fiberwise_eq_card_filter (Finset.univ.filter fun h : Fin L => w h=i) Finset.univ rank)

theorem main : H1 → H2 → OMA.R_arxiv_1909_07141_R1_H1_R1.H1 := by
  intro large glue N L w hn
  dsimp only
  intro balanced a hsum
  classical
  let : NeZero N := ⟨hn.ne'⟩
  let cnt (i : Fin 3) (j : Fin (L+1)) :=
    (Finset.univ.filter fun h : Fin L => h.val < j.val ∧ w h = i).card
  change ∀ i, cnt i (Fin.last L) = N at balanced
  let A : Fin 3 → ℕ := fun i => a i + if i=0 then N-∑ j, a j else 0
  have hA : (∑ i, A i) = N := by
    simp only [A, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    omega
  have hle (i) : a i ≤ A i := Nat.le_add_right ..
  suffices Q : ∃ (q : Fin 6 → Fin (L+1)) (o : Fin 5 → Fin 3),
      Monotone q ∧ q 0 = 0 ∧ q (Fin.last 5) = Fin.last L ∧
      ∀ i, A i ≤ ∑ j, if o j = i then cnt i (q j.succ) - cnt i (q j.castSucc) else 0 by
    obtain ⟨q,o,hq,h₀,h₅,hi⟩ := Q
    exact ⟨q,o,hq,h₀,h₅,fun i => (hle i).trans (hi i)⟩
  have sum_w (i : Fin 3) : (Finset.univ.filter fun h : Fin L => w h=i).card = N := by
    simpa [cnt, Fin.is_lt] using balanced i
  have triple (u v z : Fin 3) (huv : u≠v) (huz : u≠z) (hvz : v≠z) :
      A u + A v + A z = N := by
    rw [← hA, Fin.sum_univ_three]
    fin_cases u <;> fin_cases v <;> fin_cases z <;> first | contradiction | (simp [A] <;> omega)
  have third (u v : Fin 3) (huv : u≠v) : ∃ z, u≠z ∧ v≠z := by
    fin_cases u <;> fin_cases v <;> decide +revert
  by_cases hinj : Function.Injective A
  · by_cases hbig : ∀ i, N < A i * (A i - 1)
    · exact large N L w hn balanced A hA hbig hinj
    push Not at hbig
    obtain ⟨u, hsmall⟩ := hbig
    obtain ⟨v, huv⟩ : ∃ v : Fin 3, u ≠ v := exists_ne u |>.imp fun _ h => h.symm
    obtain ⟨z,huz,hvz⟩ := third u v huv
    apply glue N L w balanced A hA u v z huv huz hvz
    let rank := fun (h : Fin L) => Fin.ofNat N (cnt u h.castSucc)
    let gaps := fun (i : Fin 3) (r : Fin N) =>
      ((Finset.univ.filter fun h : Fin L => w h=i).filter fun h => rank h=r).card
    have hg (i) : ∑ r, gaps i r = N := (gap_total w i rank).trans (sum_w i)
    have ht := triple u v z huv huz hvz
    by_cases hp : 0 < A u
    · obtain ⟨s,hs⟩ := small_quota_window (gaps v) (gaps z) (hg v) (hg z) hp ht hsmall
      exact ⟨s, Or.inl hs⟩
    · have hu : A u = 0 := by omega
      refine ⟨0, Or.inl ?_⟩
      simp only [hu, Nat.zero_sub, Finset.range_zero, Finset.sum_empty, Nat.sub_zero]
      rw [← Nat.add_mul]
      exact ⟨by rw [hu, Nat.zero_add] at ht; rw [ht], by omega, by omega⟩
  · unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨u,v,eq,huv⟩ := hinj
    obtain ⟨z,huz,hvz⟩ := third u v huv
    apply glue N L w balanced A hA u v z huv huz hvz
    let rank := fun (h : Fin L) => Fin.ofNat N (cnt u h.castSucc)
    let g := fun (r : Fin N) =>
      ((Finset.univ.filter fun h : Fin L => w h=z).filter fun h => rank h=r).card
    obtain ⟨s, hs⟩ := repeated_window (a := A u - 1) g ((gap_total w z rank).trans (sum_w z))
    exact ⟨s,Or.inr ⟨eq,hs.trans (Nat.sub_le ..)⟩⟩

end OMA.R_arxiv_1909_07141_R1_H1_R1_H1_R1
