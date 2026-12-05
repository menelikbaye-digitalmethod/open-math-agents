import OMAStatements.S_oeis_a353654

namespace BinaryTokenRank
open OMA.S_oeis_a353654

private def pack : List Bool → List Bool
  | [] => []
  | true :: w => true :: pack w
  | false :: w => false :: true :: pack w

private def padded (w : List Bool) (z : ℕ) :=
  w ++ true :: List.replicate (w.count false + z) false

private theorem plen (w : List Bool) : (pack w).length = w.length + w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [pack, ih] <;> omega

private theorem tlen (w : List Bool) (z : ℕ) :
    (padded w z).length = (pack w).length + 1 + z := by
  simp [padded, plen]; omega

private theorem bounds (w : List Bool) (p : ℕ) :
    p * 2^w.length ≤ bits p w ∧ bits p w < (p+1)*2^w.length := by
  induction w generalizing p with
  | nil => simp [bits]
  | cons b w ih =>
    have h := ih (2*p+b.toNat)
    cases b <;> simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero] at h
      <;> simp only [bits, List.length_cons, pow_succ, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
      <;> constructor <;> nlinarith [h.1, h.2, Nat.two_pow_pos w.length]

private theorem byLength {u v : List Bool} (h : u.length < v.length) :
    bits 1 u < bits 1 v := by
  have hu := (bounds u 1).2
  have hv := (bounds v 1).1
  have hl := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_le_of_lt h)
  rw [pow_succ] at hl
  omega

private theorem byHead (p : ℕ) {u v : List Bool} (h : u.length = v.length) :
    bits p (false :: u) < bits p (true :: v) := by
  have ha := (bounds u (2*p)).2
  have hb := (bounds v (2*p+1)).1
  rw [h] at ha
  simpa [bits] using ha.trans_le hb

private theorem firstDiff (u v : List Bool) (p q z : ℕ)
    (h : (pack (false::u)).length = (pack (true::v)).length) :
    bits p (pack (false::u)) < bits p (pack (true::v)) ∧
    bits q (padded (false::u) z) < bits q (padded (true::v) z) := by
  constructor
  · apply byHead
    simpa [pack] using h
  · apply byHead
    simp [plen] at h ⊢
    omega

private theorem sameLength (u v : List Bool) (p q z : ℕ)
    (h : (pack u).length = (pack v).length) :
    bits p (pack u) < bits p (pack v) ↔ bits q (padded u z) < bits q (padded v z) := by
  induction u generalizing v p q z with
  | nil =>
    cases v with
    | nil => simp
    | cons b v => cases b <;> simp [pack] at h
  | cons a u ih =>
    cases v with
    | nil => cases a <;> simp [pack] at h
    | cons b v =>
      cases a <;> cases b
      · have h' : (pack u).length = (pack v).length := by simpa [pack] using h
        simpa [pack, padded, bits, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih v (2*(2*p)+1) (2*q) (z+1) h'
      · obtain ⟨l,r⟩ := firstDiff u v p q z h
        exact iff_of_true l r
      · obtain ⟨l,r⟩ := firstDiff v u p q z h.symm
        exact iff_of_false (not_lt_of_gt l) (not_lt_of_gt r)
      · have h' : (pack u).length = (pack v).length := by simpa [pack] using h
        simpa [pack, padded, bits] using ih v (2*p+1) (2*q+1) z h'

private theorem order (u v : List Bool) :
    bits 1 (pack u) < bits 1 (pack v) ↔ bits 1 (padded u 0) < bits 1 (padded v 0) := by
  rcases lt_trichotomy (pack u).length (pack v).length with h|h|h
  · exact iff_of_true (byLength h) (byLength (by simpa [tlen] using h))
  · exact sameLength u v 1 1 0 h
  · exact iff_of_false (not_lt_of_gt (byLength h))
      (not_lt_of_gt (byLength (by simpa [tlen] using h)))

private theorem pack_spaced (w : List Bool) : spaced (pack w) := by
  induction w with
  | nil => trivial
  | cons b w ih => cases b <;> exact ih

private theorem represents (w : List Bool) (hw : spaced w) : ∃ u, w = pack u := by
  match w with
  | [] => exact ⟨[], rfl⟩
  | true :: t =>
    obtain ⟨u,rfl⟩ := represents t hw
    exact ⟨true::u,rfl⟩
  | false :: true :: t =>
    obtain ⟨u,rfl⟩ := represents t hw
    exact ⟨false::u,rfl⟩
  | false :: false :: _ => contradiction
  | [false] => contradiction

private theorem infiniteSource : (Set.ofPred admissible).Infinite := by
  let allOnes := fun n : ℕ => bits 1 (List.replicate n true)
  have inc : StrictMono allOnes := by
    intro m n h
    exact byLength (by simpa using h)
  apply (Set.infinite_range_of_injective inc.injective).mono
  rintro x ⟨n,rfl⟩
  refine ⟨List.replicate n true, ?_, rfl⟩
  induction n with
  | zero => trivial
  | succ n ih => simpa only [List.replicate_succ, spaced] using ih

private theorem sourceLabel (n : ℕ) : ∃ w, Nat.nth admissible n = bits 1 (pack w) := by
  obtain ⟨s,hs,hn⟩ := Nat.nth_mem_of_infinite infiniteSource n
  obtain ⟨w,rfl⟩ := represents s hs
  exact ⟨w,hn⟩

private noncomputable def label (n : ℕ) := Classical.choose (sourceLabel n)

private theorem label_eq (n : ℕ) : Nat.nth admissible n = bits 1 (pack (label n)) :=
  Classical.choose_spec (sourceLabel n)

private noncomputable def listing : ℕ → ℕ
  | 0 => 1
  | n+1 => bits 1 (padded (label n) 0)

private theorem increasing : StrictMono listing := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero =>
    change bits 1 [] < bits 1 (padded _ 0)
    apply byLength
    simp [tlen]
  | succ n =>
    apply (order (label n) (label (n+1))).mp
    rw [←label_eq, ←label_eq]
    exact Nat.nth_strictMono infiniteSource (Nat.lt_succ_self n)

private theorem listing_range : Set.range listing = Set.ofPred balanced := by
  ext x
  constructor
  · rintro ⟨n,rfl⟩
    cases n with
    | zero => exact Or.inl rfl
    | succ n => exact Or.inr ⟨label n, by simp [listing,padded]⟩
  · rintro (rfl|⟨w,rfl⟩)
    · exact ⟨0,rfl⟩
    · obtain ⟨n, hn⟩ := Nat.subset_range_nth (p := admissible)
          (show admissible (bits 1 (pack w)) from ⟨pack w,pack_spaced w,rfl⟩)
      refine ⟨n+1, ?_⟩
      have eq : bits 1 (pack (label n)) = bits 1 (pack w) := (label_eq n).symm.trans hn
      have h₁ := (order (label n) w).not
      have h₂ := (order w (label n)).not
      have le₁ : ¬ bits 1 (pack (label n)) < bits 1 (pack w) := by omega
      have le₂ : ¬ bits 1 (pack w) < bits 1 (pack (label n)) := by omega
      have same := le_antisymm (not_lt.mp (h₂.mp le₂)) (not_lt.mp (h₁.mp le₁))
      simpa [listing,padded] using same

private theorem listing_eq (n : ℕ) : listing n = Nat.nth balanced n := by
  have hi : (Set.ofPred balanced).Infinite := by
    rw [← listing_range]
    exact Set.infinite_range_of_injective increasing.injective
  apply Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn listing
  · intro x hx
    rw [← listing_range] at hx
    obtain ⟨k,rfl⟩ := hx
    exact ⟨k,fun hf => (hi hf).elim,rfl⟩
  · intro k _
    rw [← listing_range]
    exact ⟨k,rfl⟩
  · exact increasing.strictMonoOn _
  · exact fun hf => (hi hf).elim

private theorem rewrite_pack (w : List Bool) :
    rewrite (pack w ++ [true]) = some (w ++ [true]) := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [pack, rewrite, ih]

private theorem appendBit (w : List Bool) (p : ℕ) :
    bits p (w ++ [true]) = 2*bits p w + 1 := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih => exact ih _

theorem result : ∀ n : ℕ, 2 ≤ n → rewritesCore (2*b (n-1)+1) (a n) := by
  intro n hn
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  let w := label j
  change rewritesCore (2*Nat.nth admissible j+1) (Nat.nth balanced (j+1))
  refine ⟨pack w ++ [true],true :: w,w.count false,?_,?_,?_⟩
  · rw [appendBit, label_eq]
  · simp [rewrite, rewrite_pack]
  · rw [← listing_eq]
    simp [listing,padded,bits,w]

private def cost (u : List Bool) := (pack u).length

@[simp] private theorem c_nil : cost [] = 0 := rfl
@[simp] private theorem c_one (u : List Bool) : cost (true::u) = cost u+1 := rfl
@[simp] private theorem c_zero (u : List Bool) : cost (false::u) = cost u+2 := rfl

/-- Fibonacci valuation of 1P(u). The old leading one remains in its
original place, while a new one is inserted at the highest place. -/
private def R : List Bool → ℕ
  | [] => 1
  | b::u => R u + Nat.fib (cost (b::u)+1)

private theorem rank_bounds (u : List Bool) :
    Nat.fib (cost u+2) ≤ R u ∧ R u < Nat.fib (cost u+3) := by
  induction u with
  | nil => decide
  | cons b u ih =>
    have e₃ := @Nat.fib_add_two (cost u+1)
    have e₄ := @Nat.fib_add_two (cost u+2)
    have e₅ := @Nat.fib_add_two (cost u+3)
    have h := @Nat.fib_le_fib_succ (cost u+1)
    cases b <;> simp only [R,c_one,c_zero] <;> constructor <;>
      simp only [Nat.add_assoc,Nat.reduceAdd] at * <;> omega

private theorem rank_pos (u : List Bool) : 0 < R u :=
  (Nat.fib_pos.mpr (by omega : 0 < cost u+2)).trans_le (rank_bounds u).1

private theorem fibIndex {m d : ℕ} (lo : Nat.fib (d+2) ≤ m) (hi : m < Nat.fib (d+3)) :
    m.greatestFib = d+2 := by
  have h := Nat.le_greatestFib.mpr lo
  have h' := Nat.greatestFib_lt.mpr hi
  omega

private theorem r_rank (u : List Bool) : r (R u) = cost u+1 := by
  simp [r, fibIndex (rank_bounds u).1 (rank_bounds u).2]

private theorem rank_surj (m : ℕ) (hm : 0 < m) : ∃ w, R w = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases lone : m = 1
    · exact ⟨[],lone.symm⟩
    have hm' : 3 ≤ m.greatestFib := Nat.le_greatestFib.mpr (by norm_num [Nat.fib_add_two]; omega)
    obtain ⟨d,hd⟩ : ∃ d, m.greatestFib=d+3 := ⟨m.greatestFib-3,by omega⟩
    have lo := Nat.fib_greatestFib_le m
    have hi := Nat.lt_fib_greatestFib_add_one m
    rw [hd] at lo hi
    have e₃ := @Nat.fib_add_two (d+1)
    have e₄ := @Nat.fib_add_two (d+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at hi e₃ e₄
    let x := m-Nat.fib (d+2)
    have xp : 0 < x := by
      dsimp [x]; have := Nat.fib_pos.mpr (by omega : 0<d+1); omega
    have xm : x < m := Nat.sub_lt hm (Nat.fib_pos.mpr (by omega))
    obtain ⟨u,hu⟩ := ih x xm xp
    have hx : x+Nat.fib (d+2)=m := by dsimp [x]; omega
    have bnd := rank_bounds u
    rw [hu] at bnd
    have iu := fibIndex bnd.1 bnd.2
    by_cases h : x < Nat.fib (d+2)
    · cases d with
      | zero => norm_num at h; omega
      | succ k =>
        simp only [Nat.add_assoc,Nat.reduceAdd] at lo hi e₃ e₄ h hx
        have ix : x.greatestFib = k+2 := fibIndex (by omega) (by simpa [Nat.add_assoc] using h)
        have cu : cost u+3=k+3 := by omega
        refine ⟨false::u, ?_⟩
        simpa [R,c_zero,hu,cu,Nat.add_assoc] using hx
    · have ix : x.greatestFib = d+2 := fibIndex (by omega) (by omega)
      have cu : cost u = d := by omega
      exact ⟨true::u, by simpa [R,hu,cu] using hx⟩

private theorem rank_width_lt {u v : List Bool} (h : cost u < cost v) : R u < R v :=
  (rank_bounds u).2.trans_le ((Nat.fib_mono (by omega : cost u+3 ≤ cost v+2)).trans (rank_bounds v).1)

private theorem rank_order (u v : List Bool) :
    R u < R v ↔ bits 1 (pack u) < bits 1 (pack v) := by
  rcases lt_trichotomy (cost u) (cost v) with h|h|h
  · exact iff_of_true (rank_width_lt h) (byLength h)
  · suffices eqcost : ∀ (u v : List Bool) (p : ℕ), cost u = cost v →
        (R u < R v ↔ bits p (pack u) < bits p (pack v)) from eqcost u v 1 h
    intro s
    induction s with
    | nil =>
      intro t p hh
      cases t with
      | nil => simp
      | cons b v => cases b <;> simp at hh
    | cons a s ih =>
      intro t p hh
      cases t with
      | nil => cases a <;> simp at hh
      | cons b t =>
        simp only [R,hh,Nat.add_lt_add_iff_right]
        cases a <;> cases b
        · exact ih t _ (by simpa using hh)
        · exact iff_of_true (rank_width_lt (by simp at hh; omega)) ((firstDiff s t p 0 0 hh).1)
        · exact iff_of_false (not_lt_of_gt (rank_width_lt (by simp at hh; omega)))
            (not_lt_of_gt (firstDiff t s p 0 0 hh.symm).1)
        · exact ih t _ (by simpa using hh)
  · exact iff_of_false (not_lt_of_gt (rank_width_lt h)) (not_lt_of_gt (byLength h))

private theorem eqRank {u v : List Bool} (h : bits 1 (pack u) = bits 1 (pack v)) : R u = R v := by
  apply le_antisymm
  · exact not_lt.mp ((rank_order v u).not.mpr (by omega))
  · exact not_lt.mp ((rank_order u v).not.mpr (by omega))

private theorem label_rank (n : ℕ) : R (label n) = n+1 := by
  let s := fun i => R (label i) - 1
  have inc : StrictMono s := by
    intro i j hj
    have h := Nat.nth_strictMono infiniteSource hj
    rw [label_eq i,label_eq j] at h
    have hi := (rank_order (label i) (label j)).mpr h
    have pos := rank_pos (label i)
    dsimp [s]; omega
  have sur : Function.Surjective s := by
    intro k
    obtain ⟨w,hw⟩ := rank_surj (k+1) (by omega)
    obtain ⟨i,hi⟩ := Nat.subset_range_nth (p := admissible)
        (show admissible (bits 1 (pack w)) from ⟨pack w,pack_spaced w,rfl⟩)
    have he := eqRank ((label_eq i).symm.trans hi)
    exact ⟨i,by dsimp [s]; omega⟩
  have sid (i : ℕ) : s i = i := by
    induction i with
    | zero =>
      obtain ⟨j,hj⟩ := sur 0
      have h := inc.monotone (Nat.zero_le j)
      omega
    | succ i ih =>
      obtain ⟨j,hj⟩ := sur (i+1)
      have jgt : i < j := by by_contra! h; have := inc.monotone h; omega
      have h₁ : s (i+1) ≤ s j := inc.monotone (Nat.succ_le_of_lt jgt)
      have h₂ := inc (Nat.lt_succ_self i)
      change s (i+1) = i+1
      change s i < s (i+1) at h₂
      omega
  have h := sid n
  have pos := rank_pos (label n)
  dsimp [s] at h
  omega

private theorem a_rank (w : List Bool) : a (R w+1) = bits 1 (padded w 0) := by
  let j := R w-1
  have hj : j+1=R w := by have := rank_pos w; dsimp [j]; omega
  have he := (label_rank j).trans hj
  have cmp (u v : List Bool) := (rank_order u v).trans (order u v)
  have l := (cmp w (label j)).not.mp (by omega)
  have r' := (cmp (label j) w).not.mp (by omega)
  change Nat.nth balanced (R w+1-1) = _
  rw [show R w+1-1=j+1 by omega, ← listing_eq]
  exact le_antisymm (not_lt.mp l) (not_lt.mp r')

private theorem f_rank (b' : Bool) (w : List Bool) : f (R (b'::w)) = R w := by
  rw [f, r_rank, R]
  omega

private theorem g_rank (b' : Bool) (w : List Bool) : g (R (b'::w)) = 1-b'.toNat := by
  have hh := rank_bounds w
  cases b' with
  | false =>
    have hc : 2*f (R (false::w)) < R (false::w) := by
      rw [f_rank,R]; change 2*R w<R w+Nat.fib (cost w+3); omega
    exact if_pos hc
  | true =>
    have hc : ¬ 2*f (R (true::w)) < R (true::w) := by
      rw [f_rank,R]; change ¬ 2*R w<R w+Nat.fib (cost w+2); omega
    exact if_neg hc

private theorem bits_append (p : ℕ) (s t : List Bool) : bits p (s++t) = bits (bits p s) t := by
  induction s generalizing p with
  | nil => rfl
  | cons b s ih => exact ih _

private theorem affine (p : ℕ) (s : List Bool) : bits p s = p*2^s.length+bits 0 s := by
  induction s generalizing p with
  | nil => simp [bits]
  | cons b s ih => simp only [bits,List.length_cons,pow_succ]; rw [ih (2*p+b.toNat), ih (2*0+b.toNat)]; ring

private theorem bitZeros (p k : ℕ) : bits p (List.replicate k false) = p*2^k := by
  induction k generalizing p with
  | zero => simp [bits]
  | succ k ih => simp [List.replicate_succ,bits,ih,pow_succ]; ring

private theorem bitOnes (p k : ℕ) : bits p (List.replicate k true) + 1 = (p+1)*2^k := by
  induction k generalizing p with
  | zero => simp [bits]
  | succ k ih => simp only [List.replicate_succ,bits,Bool.toNat_true,ih,pow_succ]; ring

private theorem a_value (w : List Bool) : a (R w+1) = (2*bits 1 w+1)*2^(w.count false) := by
  rw [a_rank, padded,bits_append]; simp [bits,bitZeros]

private theorem place (w : List Bool) : Nat.log 2 (a (R w+1)) = cost w+1 := by
  rw [a_rank]
  have h := bounds (padded w 0) 1
  have hl : (padded w 0).length = cost w+1 := by simp [tlen,cost]
  rw [hl] at h
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · simpa using h.1
  · simpa [pow_succ, Nat.mul_comm] using h.2

private theorem first (n : ℕ) (hn : 2<n) :
      let m := n-1
      let h := a (f m+1)
      a n = 2^(g m)*(h+2^(Nat.log 2 h)*(2-g m)) := by
  obtain ⟨w,hw⟩ := rank_surj (n-1) (by omega)
  have hi : R w+1=n := by omega
  cases w with
  | nil => change 1=n-1 at hw; omega
  | cons b' w =>
    dsimp only
    rw [← hw, ←hi, f_rank, g_rank, place, a_value, a_value]
    have ct : cost w = w.length+w.count false := plen w
    cases b' <;> simp [bits,ct,pow_add,pow_succ]
    · rw [affine 2 w,affine 1 w]; ring
    · rw [affine 3 w,affine 1 w]; ring

private theorem firstTwo : a 1 = 1 ∧ a 2 = 3 := by
  constructor
  · exact (listing_eq 0).symm
  · exact (a_rank []).trans rfl

private theorem f_zero : f 0 = 0 := rfl
private theorem g_zero : g 0 = 0 := rfl
private theorem f_one : f 1 = 0 := by decide
private theorem g_one : g 1 = 1 := by decide

private def trail : ℕ → ℕ → List Bool
  | 0, _ => []
  | t+1, m => decide (g m = 0) :: trail t (f m)

private theorem trail_length (k m : ℕ) : (trail k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [trail,ih]

private theorem trail_zero (k : ℕ) : trail k 0 = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [trail,f_zero,g_zero,ih,List.replicate_succ]

private theorem trail_word (w : List Bool) (t : ℕ) :
    trail (w.length+1+t) (R w) = w ++ false :: List.replicate t true := by
  induction w with
  | nil =>
    rw [show ([] : List Bool).length+1+t=t+1 by simp [Nat.add_comm]]
    simp [R,trail,g_one,f_one,trail_zero]
  | cons b' w ih =>
    have e : (b'::w).length+1+t = (w.length+1+t)+1 := by simp; omega
    rw [e,trail,g_rank,f_rank,ih]
    cases b' <;> rfl

private theorem bit_sum (k m : ℕ) :
    (∑ j ∈ Finset.range k, (1-g (f^[j] m))*2^(k-1-j)) = bits 0 (trail k m) := by
  induction k generalizing m with
  | zero => simp [bits,trail]
  | succ k ih =>
    rw [Finset.sum_range_succ']
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply, Nat.succ_sub_one,Nat.sub_zero]
    have sh (i : ℕ) : k-(i+1) = k-1-i := by omega
    have hs : (∑ i ∈ Finset.range k, (1-g (f^[i] (f m)))*2^(k-(i+1))) = bits 0 (trail k (f m)) := by
      rw [←ih (f m)]
      apply Finset.sum_congr rfl
      intro i _
      rw [sh i]
    rw [hs]
    simp only [trail,bits, Nat.mul_zero,Nat.zero_add]
    have gb : g m = 0 ∨ g m = 1 := by rw [g]; split <;> simp
    rw [affine (decide (g m=0)).toNat,trail_length]
    rcases gb with hh|hh <;> simp [hh,Nat.add_comm]

private theorem second (n : ℕ) (hn : 1 < n) :
    let m := n-1
    a n = 1+2^(r m)+∑ k ∈ Finset.range (r m), (1-g (f^[k] m))*2^(r m-1-k) := by
  obtain ⟨w,hm⟩ := rank_surj (n-1) (by omega)
  have he : R w+1=n := by omega
  dsimp only
  rw [←hm,←he,bit_sum,r_rank,a_value]
  have ht : cost w+1 = w.length+1+w.count false := by rw [show cost w=w.length+w.count false from plen w]; omega
  rw [ht,trail_word,bits_append]
  have ho := bitOnes (2*bits 0 w) (w.count false)
  simp only [bits,Bool.toNat_false,Nat.add_zero]
  rw [affine 1 w]
  simp only [pow_add,pow_one,one_mul]
  nlinarith [ho]

private theorem replicate_cost (k : ℕ) : cost (List.replicate k true) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,ih]

private theorem mers_rank (k : ℕ) : R (List.replicate k true)+1 = Nat.fib (k+3) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [List.replicate_succ,R,c_one,replicate_cost]
    have hh := @Nat.fib_add_two (k+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega

private theorem fifth (n : ℕ) (hn : 1<n) : a (Nat.fib n) = 2^(n-1)-1 := by
  by_cases h : n=2
  · subst n; exact firstTwo.1
  obtain ⟨k,rfl⟩ : ∃ k,n=k+3 := ⟨n-3,by omega⟩
  rw [←mers_rank,a_value]
  have ho := bitOnes 1 k
  simp only [List.count_replicate]
  rw [show k+3-1=k+2 by omega,pow_add]
  norm_num at ho ⊢
  omega

private def step (v : Bool) : ℕ := if v then 1 else 2

private theorem c_cons (b : Bool) (w : List Bool) : cost (b::w) = cost w+step b := by cases b <;> rfl

private theorem c_append (w t : List Bool) : cost (w++t) = cost w+cost t := by
  induction w with
  | nil => simp
  | cons b w ih => simp only [List.cons_append,c_cons,ih]; omega

private theorem c_rev (w : List Bool) : cost w.reverse = cost w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [List.reverse_cons,c_append,c_cons,ih]

private def inds : List Bool → List ℕ
  | [] => [1]
  | b::w => (cost (b::w)+1)::inds w

private theorem indices (w : List Bool) : maxIndices (R w) = inds w := by
  induction w with
  | nil =>
    change maxIndices 1 = [1]
    rw [maxIndices, dif_pos (by decide), f_one,maxIndices,dif_neg (by decide)]
    decide
  | cons b w ih =>
    rw [maxIndices, dif_pos (rank_pos _), f_rank, r_rank, ih, inds]

private theorem inds_le {i : ℕ} {w : List Bool} (hi : i ∈ inds w) : i ≤ cost w+1 := by
  induction w with
  | nil => simp [inds] at hi; subst i; decide
  | cons b w ih =>
    simp only [inds,List.mem_cons] at hi
    rcases hi with rfl|hi
    · rfl
    · have he := ih hi; rw [c_cons]; omega

private theorem inds_snoc (w : List Bool) (b : Bool) :
    inds (w++[b]) = (inds w).map (·+step b) ++ [1] := by
  induction w with
  | nil => cases b <;> rfl
  | cons v w ih =>
    simp only [List.cons_append,inds,c_cons,c_append,c_nil, Nat.zero_add, List.map_cons,ih]
    congr 1
    omega

private theorem inds_reflect (w : List Bool) :
    inds w.reverse = ((inds w).map (fun i => cost w+1-i+1)).reverse := by
  induction w with
  | nil => decide
  | cons b w ih =>
    rw [List.reverse_cons, inds_snoc, ih, inds, List.map_cons, List.reverse_cons, c_cons]
    simp only [Nat.sub_self, Nat.zero_add, List.map_reverse,List.map_map]
    congr 2
    apply List.map_congr_left
    intro i hi
    dsimp
    have := inds_le hi
    omega

private theorem rank_as_sum (w : List Bool) : ((inds w).map Nat.fib).sum = R w := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [inds,R,ih,Nat.add_comm]

private theorem revRank_word (w : List Bool) : reverseRank (R w) = R w.reverse := by
  rw [reverseRank,r_rank,indices,←rank_as_sum,inds_reflect,List.map_reverse,List.sum_reverse,List.map_map]
  rfl

private theorem revCode_word (w : List Bool) : reverseCode (R w) = bits 1 w.reverse := by
  induction w with
  | nil => rw [reverseCode,dif_neg (by decide)]; rfl
  | cons b w ih =>
    have up : 1 < R (b::w) := by
      have hh := rank_bounds (b::w)
      have g₃ : 3 ≤ cost (b::w)+2 := by cases b <;> simp
      have h₃ := Nat.fib_mono g₃
      change 2 ≤ Nat.fib (cost (b::w)+2) at h₃
      omega
    rw [reverseCode,dif_pos up, f_rank, ih,r_rank,r_rank,List.reverse_cons,bits_append,c_cons]
    cases b <;> simp [bits,step,Nat.add_assoc]

private theorem strip (v z : ℕ) : stripOrdinal ((2*v+1)*2^z-1)=v := by
  induction z with
  | zero => rw [stripOrdinal]; simp
  | succ k ih =>
    let s := (2*v+1)*2^k
    have pos : 0<s := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    rw [pow_succ, ←Nat.mul_assoc]
    change stripOrdinal (s*2-1)=v
    rw [stripOrdinal, dif_neg (by omega)]
    convert ih using 1
    dsimp [s] at *
    congr 1
    omega

private theorem fourth (n : ℕ) (hn : 1<n) : stripOrdinal (a n-1) = reverseCode (reverseRank (n-1)) := by
  obtain ⟨w,hm⟩ := rank_surj (n-1) (by omega)
  have he : R w+1=n := by omega
  rw [←hm,←he,a_value,strip,revRank_word,revCode_word,List.reverse_reverse]

private def W (j : ℕ) := 2^(zeroRuns j+1)
private def D (j : ℕ) := ∑ i ∈ Finset.range j, W i

private theorem w_block {h t : ℕ} (hh : 3 ≤ h) (ht : t < Nat.fib (h-1)) :
    W (Nat.fib h+t) = 2*W t := by
  have hp : 0 < Nat.fib h+t := by have := Nat.fib_pos.mpr (by omega : 0<h); omega
  have cut : (Nat.fib h+t).greatestFib=h := by
    apply le_antisymm
    · have hi := Nat.fib_add_one (by omega : h≠0)
      have hx : (Nat.fib h+t).greatestFib < h+1 :=
        Nat.greatestFib_lt.mpr (by omega)
      omega
    · apply Nat.le_greatestFib.mpr; omega
  have rep : (Nat.fib h+t).zeckendorf=h::t.zeckendorf := by
    rw [Nat.zeckendorf_of_pos hp,cut,Nat.add_sub_cancel_left]
  have zr : zeroRuns (Nat.fib h+t)=zeroRuns t+1 := by
    simp only [zeroRuns,rep,List.length_cons,List.mem_cons,show ¬2=h by omega,false_or]
    split
    · rename_i he
      have hl := List.length_pos_of_mem he
      omega
    · omega
  simp [W,zr,pow_succ]; ring

private theorem d_block {h t : ℕ} (hh : 3 ≤ h) (ht : t ≤ Nat.fib (h-1)) :
    D (Nat.fib h+t) = D (Nat.fib h)+2*D t := by
  rw [D,Finset.sum_range_add,D,D,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  exact w_block hh ((Finset.mem_range.mp hk).trans_le ht)

private theorem d_one : D 1=2 := by simp [D,W,zeroRuns]
private theorem d_two : D 2=4 := by
  have ze : Nat.zeckendorf 1=[2] := by
    rw [Nat.zeckendorf_of_pos (by decide : 0<1)]
    change 2 :: Nat.zeckendorf 0 = _
    rw [Nat.zeckendorf_zero]
  have dh : D 2=D 1+W 1 := Finset.sum_range_succ _ _
  rw [dh,d_one]
  simp only [W,zeroRuns,ze]; decide

private theorem d_fib (h : ℕ) (hh : 2 ≤ h) : D (Nat.fib h) = 2^(h-1) := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    by_cases h₂ : h=2
    · subst h; exact d_one
    by_cases h₃ : h=3
    · subst h; exact d_two
    obtain ⟨k,rfl⟩ : ∃ k,h=k+4 := ⟨h-4,by omega⟩
    have e : Nat.fib (k+4)=Nat.fib (k+3)+Nat.fib (k+2) := by rw [Nat.add_comm (Nat.fib (k+3)) _]; exact @Nat.fib_add_two (k+2)
    rw [e,d_block (by omega) (by simp), ih (k+3) (by omega) (by omega),
      ih (k+2) (by omega) (by omega)]
    rw [show k+3-1=k+2 by omega,show k+2-1=k+1 by omega,show k+4-1=k+3 by omega]
    simp only [pow_succ]; ring

private def compl (w : List Bool) := Nat.fib (cost w+3)-1-R w
private def centerWord (w : List Bool) := (bits 1 w+1)*2^(w.count false)

private theorem compl_lt (w : List Bool) : compl w < Nat.fib (cost w+1) := by
  have h := rank_bounds w
  have e := @Nat.fib_add_two (cost w+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at e
  dsimp [compl]; omega

private theorem compl_one (w : List Bool) : compl (true::w) = compl w := by
  have h := rank_bounds w
  have e := @Nat.fib_add_two (cost w+2)
  simp only [compl,R,c_one,Nat.add_assoc,Nat.reduceAdd] at *; omega

private theorem compl_zero (w : List Bool) : compl (false::w) = Nat.fib (cost w+2)+compl w := by
  have h := rank_bounds w
  have e := @Nat.fib_add_two (cost w+2)
  have e' := @Nat.fib_add_two (cost w+3)
  simp only [compl,R,c_zero,Nat.add_assoc,Nat.reduceAdd] at *; omega

private theorem cost_rep (w : List Bool) : cost w=w.length+w.count false := plen w

private theorem center_one (w : List Bool) : centerWord (true::w)=centerWord w+2^(cost w+1) := by
  simp [centerWord,bits,cost_rep,pow_succ,pow_add]
  rw [affine 3 w,affine 1 w]; ring

private theorem center_zero (w : List Bool) : centerWord (false::w)=2*centerWord w+2^(cost w+1) := by
  simp [centerWord,bits,cost_rep,pow_succ,pow_add]
  rw [affine 2 w,affine 1 w]; ring

private theorem endpoint (w : List Bool) : centerWord w+D (compl w)=2^(cost w+1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b with
    | false =>
      rw [compl_zero,center_zero,c_zero]
      by_cases z : cost w=0
      · have hz := compl_lt w
        rw [z] at hz
        have hz' : compl w=0 := by change compl w<1 at hz; omega
        rw [z,hz'] at ih ⊢
        change centerWord w + 0 = 2 at ih
        change 2*centerWord w+2+D 1=8
        rw [d_one]; omega
      · rw [d_block (by omega) (by have h:=compl_lt w; simpa using h.le),d_fib _ (by omega)]
        rw [show cost w+2-1=cost w+1 by omega] 
        simp only [pow_succ] at ih ⊢
        omega
    | true =>
      rw [compl_one,center_one,c_one,pow_succ]
      omega

private theorem stol_word (w : List Bool) :
    stolRow (cost w+1) (R w-Nat.fib (cost w+2))=w.count false := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have z₁ := rank_bounds w
    have e₃ := @Nat.fib_add_two (cost w+1)
    have e₄ := @Nat.fib_add_two (cost w+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at e₃ e₄
    cases b with
    | false =>
      simp only [R,c_zero,List.count_cons_self,Nat.add_assoc,Nat.reduceAdd]
      rw [stolRow,if_pos (by omega)]
      have off : R w+Nat.fib (cost w+3)-Nat.fib (cost w+4) = R w-Nat.fib (cost w+2) := by omega
      rw [off,ih]; omega
    | true =>
      simp only [R,c_one,List.count_cons_of_ne (by decide : true≠false),Nat.add_assoc,Nat.reduceAdd]
      cases h : cost w with
      | zero =>
        have hz := cost_rep w
        rw [h] at hz
        change 0=w.count false
        omega
      | succ k =>
        rw [h] at e₃ e₄ z₁ ih
        have e₂ := @Nat.fib_add_two (k+1)
        simp only [Nat.add_assoc,Nat.reduceAdd] at e₂ e₃ e₄ z₁ ih ⊢
        rw [stolRow,if_neg (by omega)]
        have off : R w+Nat.fib (k+3)-Nat.fib (k+4)-Nat.fib (k+1) = R w-Nat.fib (k+3) := by omega
        rw [off,ih]

private theorem stol_rank (w : List Bool) : stolZeros (R w+1)=w.count false := by
  simpa [stolZeros,r_rank] using stol_word w

private noncomputable def center (m : ℕ) := (a (m+1)+2^stolZeros (m+1))/2
private def J (m : ℕ) := Nat.fib (r m+2)-1-m

private theorem twice (m : ℕ) (hm : 0 < m) : 2*center m=a (m+1)+2^stolZeros (m+1) := by
  obtain ⟨w,rfl⟩ := rank_surj m hm
  dsimp only [center]
  rw [a_value,stol_rank]
  have he : (2*bits 1 w+1)*2^w.count false + 2^w.count false = 2*centerWord w := by dsimp [centerWord]; ring
  rw [he,Nat.mul_div_cancel_left _ (by decide : 0<2)]

private theorem center_eq (w : List Bool) : center (R w) = centerWord w := by
  have eq := twice (R w) (rank_pos w)
  rw [a_value,stol_rank] at eq
  dsimp [centerWord]
  nlinarith

private theorem global_endpoint (m : ℕ) (hm : 0 < m) : center m+D (J m)=2^(r m) := by
  obtain ⟨w,rfl⟩ := rank_surj m hm
  rw [center_eq,J,r_rank]
  exact endpoint w

private theorem cstep (m : ℕ) (hm : 0 < m) : center (m+1)=center m+W (countdown m-1) := by
  obtain ⟨w,hw⟩ := rank_surj m hm
  let d := cost w
  have range := rank_bounds w
  rw [hw] at range
  change Nat.fib (d+2)≤ m ∧ m<Nat.fib (d+3) at range
  have rm : r m=d+1 := hw ▸ r_rank w
  have lo := global_endpoint m hm
  have hi := global_endpoint (m+1) (by omega)
  have rpos : 0 < Nat.fib (d+2) := Nat.fib_pos.mpr (by omega)
  simp only [J,rm,Nat.add_assoc,Nat.reduceAdd] at lo
  dsimp only [countdown]
  by_cases h : m+1 < Nat.fib (d+3)
  · have nxt : r (m+1)=d+1 := by
      simp [r,fibIndex (d := d) (by omega : Nat.fib (d+2) ≤ m+1) h]
    rw [nxt]
    simp only [J,nxt,Nat.add_assoc,Nat.reduceAdd] at hi
    let j := Nat.fib (d+3)-1-(m+1)
    have old : Nat.fib (d+3)-1-m=j+1 := by dsimp [j]; omega
    have new : Nat.fib (d+1+2)-(m+1)-1=j := by change Nat.fib (d+3)-(m+1)-1=j; dsimp [j]; omega
    rw [new]
    rw [old] at lo 
    have stepSum : D (j+1)=D j+W j := Finset.sum_range_succ _ _
    rw [stepSum] at lo
    change center (m+1)+D j=_ at hi
    omega
  · have boundary : m+1=Nat.fib (d+3) := by omega
    have h₄ := Nat.fib_lt_fib_succ (by omega : 2≤d+3)
    have nxt : r (m+1)=d+2 := by
      have id := fibIndex (d := d+1) boundary.ge (boundary.trans_lt h₄)
      dsimp [r]; omega
    have f₄ := @Nat.fib_add_two (d+2)
    simp only [Nat.add_assoc,Nat.reduceAdd] at f₄
    have endj : Nat.fib (d+3)-1-m=0 := by omega
    rw [endj] at lo
    change center m+0=2^(d+1) at lo
    simp only [J,nxt,Nat.add_assoc,Nat.reduceAdd] at hi ⊢
    let j := Nat.fib (d+2)-1
    have hj : j+1=Nat.fib (d+2) := by dsimp [j]; omega
    have curr : Nat.fib (d+4)-1-(m+1)=j := by dsimp [j]; omega
    have usej : Nat.fib (d+4)-(m+1)-1=j := by dsimp [j]; omega
    rw [curr] at hi
    rw [usej]
    have sums : D (j+1)=D j+W j := Finset.sum_range_succ _ _
    rw [hj,d_fib _ (by omega),show d+2-1=d+1 by omega] at sums
    rw [show d+2=(d+1)+1 by omega,pow_succ] at hi
    omega

private theorem csum (k : ℕ) : center (k+1)=2+∑ j ∈ Finset.range k, W (countdown (j+1)-1) := by
  induction k with
  | zero => have e := center_eq []; simpa [R,centerWord,bits] using e
  | succ k ih =>
    rw [cstep (k+1) (by omega),ih,Finset.sum_range_succ]; omega

private theorem third (n : ℕ) (hn : 1<n) :
    a n = 2*(2+∑ k ∈ Finset.range (n-2), 2^(zeroRuns (countdown (k+1)-1)+1)) - 2^(stolZeros n) := by
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  have eq := twice (k+1) (by omega)
  rw [csum] at eq
  simp only [Nat.add_assoc,Nat.reduceAdd] at eq
  simp only [Nat.add_sub_cancel]
  change a (k+2)=2*(2+∑ j ∈ Finset.range k, W (countdown (j+1)-1))-2^stolZeros (k+2)
  omega

end BinaryTokenRank

theorem OMA.solution : type_of% @OMA.S_oeis_a353654.main :=
  ⟨BinaryTokenRank.result, BinaryTokenRank.firstTwo.1, BinaryTokenRank.firstTwo.2,
    BinaryTokenRank.first, BinaryTokenRank.second, BinaryTokenRank.third,
    BinaryTokenRank.fourth, BinaryTokenRank.fifth⟩

