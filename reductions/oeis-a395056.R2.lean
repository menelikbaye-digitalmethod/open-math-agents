import OMAStatements.S_oeis_a395056

/-!
Ron Gordon’s prime omission problem, OEIS A395056.
The elementary reduction below needs ordinary binary Goldbach only on multiples of four.
For large inputs it also admits the capped ternary route from Mapika’s merged reduction
R1. The prefix and index conversion lemmas, and the capped-triple conversion, are
from that reduction (Mapika, commit 0f1652c01e). The residue-class argument and
prime-factor choice in bounded_deficits provide the new reduction.
-/
namespace OMA.R_oeis_a395056_R2
open OMA.S_oeis_a395056 Finset

theorem prefix_succ (k : ℕ) : (∑ i ∈ range (k+1), h i) = (∑ i ∈ range k, h i) + h k := sum_range_succ _ _

theorem h_strict : StrictMono h := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => simp [h]
  | succ i => exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)

theorem h_pos (i : ℕ) : 0 < h i :=
  lt_of_lt_of_le (show 0<h 0 by decide) (h_strict.monotone (Nat.zero_le i))

theorem prefix_strict : StrictMono (fun k : ℕ => ∑ i ∈ range k, h i) := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [prefix_succ]
  exact Nat.lt_add_of_pos_right (h_pos k)

theorem first_prefix {n : ℕ} (hn : 0 < n) :
    ∃ j : ℕ, (∑ i ∈ range j, h i) < n ∧ n ≤ (∑ i ∈ range (j+1), h i) := by
  classical
  have bound : ∃ k, n ≤ (∑ i ∈ range k, h i) := ⟨n, prefix_strict.id_le n⟩
  cases e : Nat.find bound with
  | zero =>
    have h := Nat.find_spec bound
    rw [e] at h
    simp at h
    omega
  | succ j =>
    refine ⟨j,?_,e ▸ Nat.find_spec bound⟩
    exact lt_of_not_ge (Nat.find_min bound (show j<Nat.find bound by omega))

theorem deficit_lt {j n : ℕ} (lo : (∑ i ∈ range j, h i) < n) : (∑ i ∈ range (j+1), h i)-n < h j := by
  rw [prefix_succ]
  have := h_pos j
  omega

private theorem idx_left {v : ℕ} (hv : v=1 ∨ v.Prime) : h ((if v = 1 then 0 else Nat.count Nat.Prime v + 1)) = v := by
  rcases hv with rfl | pv
  · simp [h]
  · simp [pv.ne_one,h,Nat.nth_count pv]

theorem indices_of_values {j : ℕ} (D : Finset ℕ)
    (hv : ∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v ≤ h j) :
    ∃ U ⊆ range (j+1), U.card ≤ D.card ∧ ∑ i ∈ U, h i = ∑ v ∈ D, v := by
  refine ⟨D.image (fun v : ℕ => if v=1 then 0 else Nat.count Nat.Prime v + 1),?_,card_image_le,?_⟩
  · intro i hi
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hi
    have := (h_strict.le_iff_le).mp ((idx_left (hv v hv').1).trans_le (hv v hv').2)
    exact mem_range.mpr (by omega)
  · rw [sum_image]
    · exact sum_congr rfl (fun v hm => idx_left (hv v hm).1)
    · intro x hx y hy he
      calc x = h ((if x = 1 then 0 else Nat.count Nat.Prime x + 1)) := (idx_left (hv x hx).1).symm
           _ = h ((if y = 1 then 0 else Nat.count Nat.Prime y + 1)) := congrArg h he
           _ = y := idx_left (hv y hy).1

theorem omit_deficit {n j : ℕ} (hn : n ≤ (∑ i ∈ range (j+1), h i)) {D : Finset ℕ}
    (hc : D.card ≤ 3) (hv : ∀ v ∈ D, (v=1 ∨ v.Prime) ∧ v ≤ h j)
    (hs : ∑ v ∈ D, v = (∑ i ∈ range (j+1), h i)-n) : ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S, h i = n := by
  obtain ⟨U,hsub,hcard,hu⟩ := indices_of_values D hv
  refine ⟨j+1,U,hsub,hcard.trans hc,?_⟩
  have hi := sum_sdiff (f:=h) hsub
  change _ + _ = (∑ i ∈ range (j+1), h i) at hi
  omega

private theorem factor_three_mod_four (n : ℕ) (hr : n%4=3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p%4=3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n.Prime
    · exact ⟨n,hn,dvd_rfl,hr⟩
    obtain ⟨a,da,ha,an⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n)).mp hn
    obtain ⟨b,rfl⟩ := da
    have bpos : 0<b := by by_contra! he; simp [show b=0 by omega] at hr
    have blt : b<a*b := by nlinarith
    have hcase : a%4=3 ∨ b%4=3 := by
      rw [Nat.mul_mod] at hr
      have h1 := Nat.mod_lt a (by decide : 0<4)
      have h2 := Nat.mod_lt b (by decide : 0<4)
      interval_cases a%4 <;> interval_cases b%4 <;> simp_all
    rcases hcase with h|h
    · obtain ⟨p,hp,hd,hr⟩ := ih a an h
      exact ⟨p,hp,dvd_mul_of_dvd_left hd b,hr⟩
    · obtain ⟨p,hp,hd,hr⟩ := ih b blt h
      exact ⟨p,hp,dvd_mul_of_dvd_right hd a,hr⟩

private theorem double_distinct {m p q : ℕ} (hm : 8 ≤ m) (h4 : 4 ∣ m)
    (hp : p.Prime) (hs : p+q=m) : p≠q := by
  rintro rfl
  rcases hp.eq_two_or_odd with h|h <;> omega

private theorem triple_sum {d v p q : ℕ} (hv : v=1 ∨ v.Prime) (hp : p.Prime) (hq : q.Prime)
    (ne : p≠q) (np : v≠p) (nq : v≠q) (eqn : v+p+q=d) :
    ∃ D : Finset ℕ, D.card ≤ 3 ∧ (∀ z∈D, (z=1 ∨ z.Prime) ∧ z ≤ d) ∧ ∑ z∈D,z=d := by
  refine ⟨{v,p,q},?_,?_,?_⟩
  · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  · intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact ⟨hv,by omega⟩
    · exact ⟨Or.inr hp,by omega⟩
    · exact ⟨Or.inr hq,by omega⟩
  · simpa [np,nq,ne,add_assoc] using eqn

theorem bounded_deficits {B d : ℕ} (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → 4 ∣ m →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) (hd : d ≤ B) :
    ∃ D : Finset ℕ, D.card ≤ 3 ∧ (∀ v∈D, (v=1 ∨ v.Prime) ∧ v ≤ d) ∧ ∑ v∈D,v=d := by
  by_cases small : d<8
  · interval_cases d
    · exact ⟨∅,by decide⟩
    · exact ⟨{1},by decide⟩
    · exact ⟨{2},by decide⟩
    · exact ⟨{3},by decide⟩
    · exact ⟨{1,3},by decide⟩
    · exact ⟨{5},by decide⟩
    · exact ⟨{1,2,3},by decide⟩
    · exact ⟨{7},by decide⟩
  by_cases dp : d.Prime
  · exact ⟨{d},by simp,by simpa using Or.inr (a:=d=1) dp,by simp⟩
  by_cases h0 : d%4=0
  · obtain ⟨p,q,pp,pq,he⟩ := gold d (by omega) hd (by omega)
    have ne := double_distinct (by omega : 8 ≤ d) (by omega) pp he
    refine ⟨{p,q},(card_insert_le ..).trans (by simp),?_,by simp [ne,he]⟩
    intro z hz
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact ⟨Or.inr pp,by omega⟩
    · exact ⟨Or.inr pq,by omega⟩
  have hv : ∃ v : ℕ, (v=1 ∨ v.Prime) ∧ v ≤ d ∧ 8 ≤ d-v ∧ 4 ∣ d-v ∧
      ∀ p q : ℕ, p.Prime → q.Prime → p+q=d-v → v≠p := by
    by_cases h1 : d%4=1
    · exact ⟨1,Or.inl rfl,by omega,by omega,by omega,fun p _ hp _ _ => hp.ne_one.symm⟩
    by_cases h2 : d%4=2
    · refine ⟨2,Or.inr Nat.prime_two,by omega,by omega,by omega,?_⟩
      intro p q _ hq he eqn
      rcases hq.eq_two_or_odd with h|h <;> omega
    obtain ⟨v,pv,vd,vr⟩ := factor_three_mod_four d (by omega)
    have vlt : v<d := (Nat.le_of_dvd (by omega) vd).lt_of_ne (fun h => dp (h ▸ pv))
    obtain ⟨s,es⟩ := vd
    have sodd : s%4=1 := by
      have hr : d%4=3 := by omega
      rw [es,Nat.mul_mod,vr] at hr
      omega
    have sg : 5 ≤ s := by
      by_contra! h
      have : s=1 := by omega
      simp [this] at es
      omega
    have gap : 5*v ≤ d := by rw [es]; nlinarith
    refine ⟨v,Or.inr pv,vlt.le,by omega,by omega,?_⟩
    intro p q _ pq eqn vpeq
    have dv : v  ∣  q := by
      have he : v+v+q=d := by omega
      have : v ∣ v+v+q := he ▸ (show v ∣ d from ⟨s,es⟩)
      exact (Nat.dvd_add_right (dvd_add dvd_rfl dvd_rfl)).mp this
    have veq := (Nat.prime_dvd_prime_iff_eq pv pq).mp dv
    omega
  obtain ⟨v,hv,vd,h8,h4,avoid⟩ := hv
  obtain ⟨p,q,pp,pq,he⟩ := gold (d-v) h8 (by omega) h4
  exact triple_sum hv pp pq (double_distinct h8 h4 pp he)
    (avoid p q pp pq he) (avoid q p pq pp (by omega)) (by omega)

private theorem large_odd_deficit {n j B m : ℕ} (tri : ∀ m : ℕ, B < m → Odd m →
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
    p + q + r = m ∧ 2 * p ≤ m + 1 ∧ 2 * q ≤ m + 1 ∧ 2 * r ≤ m + 1)
    (hi : n≤(∑ i ∈ range (j+1), h i)) (me : m=(∑ i ∈ range (j+1), h i)-n) (hm : B < m)
    (odd : Odd m) (cap : m+1≤2*h j+1) : ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S, h i = n := by
  obtain ⟨p,q,r,hp,hq,hr,hpq,hpr,hqr,sum,hp',hq',hr'⟩ := tri m hm odd
  apply omit_deficit (D:={p,q,r}) hi
  · exact (card_insert_le ..).trans (Nat.succ_le_succ ((card_insert_le ..).trans (by simp)))
  · intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · exact ⟨Or.inr hp,by omega⟩
    · exact ⟨Or.inr hq,by omega⟩
    · exact ⟨Or.inr hr,by omega⟩
  · simp [hpq,hpr,hqr]
    omega

theorem omit_binary {B n j : ℕ} (lo : (∑ i ∈ range j,h i)<n)
    (hi : n ≤ ∑ i ∈ range (j+1),h i) (bd : (∑ i ∈ range (j+1),h i)-n ≤ B)
    (gold : ∀ m : ℕ, 8 ≤ m → m ≤ B → 4 ∣ m →
      ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) :
    ∃ k : ℕ, ∃ S ⊆ range k, S.card ≤ 3 ∧ ∑ i ∈ range k \ S,h i=n := by
  obtain ⟨D,c,hv,hs⟩ := bounded_deficits gold bd
  exact omit_deficit hi c (fun v h => ⟨(hv v h).1,(hv v h).2.trans (deficit_lt lo).le⟩) hs

/-- The finite theorem of Oliveira e Silva, Herzog and Pardi implies this directly.
Only multiples of four are needed, and repeated summands are allowed. -/
def H1 : Prop := ∀ m : ℕ, 8 ≤ m → m ≤ 4000000000000000000 → 4 ∣ m →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m

/-- Alternative sufficient large-input theorems. Either the binary statement on
multiples of four or the capped odd ternary statement suffices. -/
def H2 : Prop :=
  (∀ m : ℕ, 4000000000000000000 < m → 4 ∣ m →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=m) ∨
  (∀ m : ℕ, 4000000000000000000 < m → Odd m →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p≠q ∧ p≠r ∧ q≠r ∧
    p+q+r=m ∧ 2*p ≤ m+1 ∧ 2*q ≤ m+1 ∧ 2*r ≤ m+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395056.main := by
  intro gold tail n hn
  obtain ⟨j,lo,hi⟩ := first_prefix (show 0<n by omega)
  let d := (∑ i ∈ range (j+1),h i)-n
  have hd : d < h j := deficit_lt lo
  by_cases sm : d ≤ 4000000000000000000
  · exact omit_binary lo hi sm gold
  rcases tail with binary|tri
  · apply omit_binary (B:=d) lo hi le_rfl
    intro m hm _ hm4
    by_cases hle : m ≤ 4000000000000000000
    · exact gold m hm hle hm4
    · exact binary m (by omega) hm4
  rcases Nat.even_or_odd d with he|ho
  · let q := h (j+1)
    have prime : q.Prime := Nat.prime_nth_prime j
    have dq : d < q := hd.trans (h_strict (Nat.lt_succ_self j))
    have odd : Odd q := prime.odd_of_ne_two (by omega)
    have step : (∑ i ∈ range ((j+1)+1), h i) = (∑ i ∈ range (j+1), h i)+q := prefix_succ _
    have diff : d+q = (∑ i ∈ range ((j+1)+1), h i)-n := by
      dsimp [d]
      omega
    exact large_odd_deficit (j:=j+1) tri (by omega) diff (by omega) (he.add_odd odd) (by dsimp [q] at *; omega)
  · exact large_odd_deficit tri hi rfl (by omega) ho (by omega)


end OMA.R_oeis_a395056_R2
