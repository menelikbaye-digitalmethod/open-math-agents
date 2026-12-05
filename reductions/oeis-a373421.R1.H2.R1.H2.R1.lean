import OMAReductions.R_oeis_a373421_R1_H2_R1

/- The complete-divisor and product lemmas are adapted from @timzbinden08-afk,
proofs/oeis-a373421.R1.H2.R1.H1.lean, under the upstream Apache-2.0 license.
Margenstern's product lemma is also Lemma 4 in Somu and Tran (2024). -/
namespace PracticalPentagonal
open OMA.S_oeis_a373421

/-- Every number up to the total of a complete finset is a sum of some of its elements. -/
lemma complete_subsetSum (S : Finset ℕ) (hS : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y)) :
    ∀ N ≤ ∑ y ∈ S, y, ∃ T ⊆ S, ∑ y ∈ T, y = N := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro N hN
    exact ⟨∅, Finset.empty_subset _, by simp at hN ⊢; omega⟩
  | insert M S hlt ih =>
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    have hS' : (∀ x ∈ S, x ≤ 1 + ∑ y ∈ S.filter (· < x), y) := by
      intro x hx
      have h1 := hS x (Finset.mem_insert_of_mem hx)
      have hxM := hlt x hx
      rwa [Finset.filter_insert, if_neg (by omega)] at h1
    have hM := hS M (Finset.mem_insert_self M S)
    rw [Finset.filter_insert, if_neg (lt_irrefl M), Finset.filter_true_of_mem hlt] at hM
    intro N hN
    rw [Finset.sum_insert hMS] at hN
    by_cases h : N ≤ ∑ y ∈ S, y
    · obtain ⟨T, hT, hsum⟩ := ih hS' N h
      exact ⟨T, hT.trans (Finset.subset_insert M S), hsum⟩
    · obtain ⟨T, hT, hsum⟩ := ih hS' (N - M) (by omega)
      refine ⟨insert M T, Finset.insert_subset_insert M hT, ?_⟩
      have hMT : M ∉ T := fun h => hMS (hT h)
      rw [Finset.sum_insert hMT, hsum]
      omega

/-- The divisors of a practical number form a complete finset. -/
lemma complete_divisors {m : ℕ} (hm : IsPractical m) : (∀ x ∈ m.divisors, x ≤ 1 + ∑ y ∈ m.divisors.filter (· < x), y) := by
  intro x hx
  have hxm : x ≤ m := Nat.divisor_le hx
  have hx0 : 0 < x := Nat.pos_of_mem_divisors hx
  obtain ⟨T, hT, hsum⟩ := hm.2 (x - 1) (by omega)
  have hsub : T ⊆ m.divisors.filter (· < x) := by
    intro d hd
    rw [Finset.mem_filter]
    refine ⟨hT hd, ?_⟩
    have hdle : d ≤ ∑ i ∈ T, i := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hd
    omega
  have h2 : ∑ i ∈ T, i ≤ ∑ y ∈ m.divisors.filter (· < x), y :=
    Finset.sum_le_sum_of_subset (f := fun i : ℕ => i) hsub
  omega

/-- A practical number represents every number up to the sum of its divisors. -/
lemma practical_subsetSum_sigma {m : ℕ} (hm : IsPractical m) {N : ℕ}
    (hN : N ≤ ∑ d ∈ m.divisors, d) : ∃ T ⊆ m.divisors, ∑ d ∈ T, d = N :=
  complete_subsetSum _ (complete_divisors hm) N hN

/-- Margenstern's lemma: if `m` is practical and `0 < n ≤ σ(m) + 1` then `m * n` is practical. -/
lemma practical_mul {m n : ℕ} (hm : IsPractical m) (hn0 : 0 < n)
    (hn : n ≤ ∑ d ∈ m.divisors, d + 1) : IsPractical (m * n) := by
  have hmn : 0 < m * n := Nat.mul_pos hm.1 hn0
  refine ⟨hmn, ?_⟩
  intro N hN
  have hr : N % n < n := Nat.mod_lt _ hn0
  have hq : N / n ≤ m := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact hN)
  obtain ⟨R, hR, hRs⟩ := practical_subsetSum_sigma hm (N := N % n) (by omega)
  obtain ⟨Q, hQ, hQs⟩ := hm.2 (N / n) hq
  refine ⟨R ∪ Q.image (n * ·), ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact Nat.mem_divisors.mpr
        ⟨Dvd.dvd.mul_right (Nat.dvd_of_mem_divisors (hR hx)) n, hmn.ne'⟩
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      refine Nat.mem_divisors.mpr ⟨?_, hmn.ne'⟩
      rw [Nat.mul_comm m n]
      exact Nat.mul_dvd_mul_left n (Nat.dvd_of_mem_divisors (hQ hd))
  · have hdisj : Disjoint R (Q.image (n * ·)) := by
      rw [Finset.disjoint_left]
      intro x hxR hxQ
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxQ
      have hd0 : 0 < d := Nat.pos_of_mem_divisors (hQ hd)
      have h1 : n * d ≤ N % n := by
        rw [← hRs]; exact Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) hxR
      have h2 : n ≤ n * d := Nat.le_mul_of_pos_right n hd0
      omega
    rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hn0 h),
      ← Finset.mul_sum, hRs, hQs]
    have := Nat.div_add_mod N n
    omega

lemma practical_one : IsPractical 1 := by
  refine ⟨Nat.one_pos, ?_⟩
  intro m hm
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

lemma one_le_sigma {m : ℕ} (hm : 0 < m) : 1 ≤ ∑ d ∈ m.divisors, d :=
  Finset.single_le_sum (f := fun d => d) (fun i _ => Nat.zero_le i)
    (Nat.one_mem_divisors.mpr hm.ne')

lemma practical_two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => simpa using practical_one
  | succ a ih =>
    rw [pow_succ]
    exact practical_mul ih (by norm_num) (by have := one_le_sigma ih.1; omega)

/-- Scaling every divisor of m by k gives distinct divisors of k*m. -/
theorem sigma_mul_lower (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k * (∑ d ∈ m.divisors, d) ≤ ∑ d ∈ (k*m).divisors, d := by
  let S := m.divisors.image (k * ·)
  have sub : S ⊆ (k*m).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left k (Nat.dvd_of_mem_divisors hd),
      (Nat.mul_pos hk hm).ne'⟩
  have H := Finset.sum_le_sum_of_subset (f:=fun x : ℕ => x) sub
  dsimp [S] at H
  rwa [Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left hk eq),
    ← Finset.mul_sum] at H

theorem practical_smooth (a b : ℕ) (ha : 1≤a) : IsPractical (2^a*3^b) := by
  induction b with
  | zero => simpa using practical_two_pow a
  | succ b ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    apply practical_mul ih (by decide)
    have H : 2 ≤ 2^a*3^b := by
      exact le_trans (by simpa using (Nat.pow_le_pow_right (by decide : 0<2) ha))
        (Nat.le_mul_of_pos_right _ (by positivity))
    have H' := Finset.single_le_sum (f:=fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ih.1.ne')
    omega

end PracticalPentagonal


namespace PracticalPentagonal
open OMA.S_oeis_a373421

theorem even_index (x : ℕ) : polygonal (2*x) = x*(6*x-1) := by
  unfold polygonal
  rw [show 3*(2*x)=6*x by ring, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide : 0<2)]

theorem cast_even_index (q x : ℕ) : (polygonal (2*x) : ZMod q) = x*(6*x-1) := by
  rw [even_index]
  cases x with
  | zero => simp
  | succ x =>
    have h : 1≤6*(x+1) := by omega
    push_cast [Nat.cast_sub h]
    ring

/-- Even-indexed pentagonal numbers permute the residues modulo any 2-3-smooth modulus. -/
theorem even_index_surjective (a b n : ℕ) :
    ∃ u < 2^a*3^b, polygonal (2*u) ≡ n [MOD 2^a*3^b] := by
  let t := 2^a * 3^b
  have ht : 0<t := by dsimp [t]; positivity
  have : NeZero t := ⟨ht.ne'⟩
  let f (x : ZMod t) := x*(6*x-1)
  have inj : Function.Injective f := by
    intro x y eq
    let z : ℤ := 6*((x+y).val:ℤ)-1
    have h2 : IsCoprime z 2 := ⟨-1, 3*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have h3 : IsCoprime z 3 := ⟨-1, 2*((x+y).val:ℤ), by dsimp [z]; ring⟩
    have cp : IsCoprime z (t:ℤ) := by
      dsimp [t]; exact h2.pow_right.mul_right h3.pow_right
    have U := (ZMod.coe_int_isUnit_iff_isCoprime z t).mpr cp.symm
    have cz : (z : ZMod t) = 6*(x+y)-1 := by
      dsimp [z]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [cz] at U
    apply U.mul_left_cancel
    dsimp [f] at eq
    linear_combination eq
  obtain ⟨x,xe⟩ := Finite.surjective_of_injective inj (n : ZMod t)
  refine ⟨x.val, ZMod.val_lt x, ?_⟩
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  rw [cast_even_index]
  change (x.val : ZMod t)*(6*(x.val : ZMod t)-1) = _
  rwa [ZMod.natCast_zmod_val]

/-- Three consecutive lifts suffice in the two split classes modulo 5 when
the step is chosen in the corresponding class modulo 5. -/
theorem five_lift (a b n : ℕ)
    (cl : (n%5=0 ∧ ((2^a*3^b)%5=2 ∨ (2^a*3^b)%5=3)) ∨
          (n%5=2 ∧ ((2^a*3^b)%5=1 ∨ (2^a*3^b)%5=4))) :
    ∃ v < 3*(2^a*3^b), polygonal (2*v) ≡ n [MOD 5*(2^a*3^b)] := by
  let t := 2^a * 3^b
  have tp : 0<t := by dsimp [t]; positivity
  obtain ⟨u,ul,root⟩ := even_index_surjective a b n
  have tab : ∀ A B R : ZMod 5, ((R=0 ∧ (B=2 ∨ B=3)) ∨ (R=2 ∧ (B=1 ∨ B=4))) →
      ∃ j : Fin 3, (A+j.val*B)*(6*(A+j.val*B)-1)=R := by decide
  have cond : (((n:ZMod 5)=0 ∧ ((t:ZMod 5)=2 ∨ (t:ZMod 5)=3)) ∨
      ((n:ZMod 5)=2 ∧ ((t:ZMod 5)=1 ∨ (t:ZMod 5)=4))) := by
    have tr (v c : ℕ) (hc : c<5) (eq : v%5=c) : (v:ZMod 5) = c :=
      (ZMod.natCast_eq_natCast_iff ..).mpr (Eq.trans eq (Nat.mod_eq_of_lt hc).symm)
    rcases cl with ⟨hr,ht|ht⟩|⟨hr,ht|ht⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inl (tr t 2 (by decide) ht)⟩
    · exact Or.inl ⟨tr n 0 (by decide) hr, Or.inr (tr t 3 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 2 (by decide) hr, Or.inl (tr t 1 (by decide) ht)⟩
    · exact Or.inr ⟨tr n 2 (by decide) hr, Or.inr (tr t 4 (by decide) ht)⟩
  obtain ⟨j,done⟩ := tab u t n cond
  have jt : j.val*t ≤ 2*t := Nat.mul_le_mul_right t (by omega)
  refine ⟨u+j.val*t,by change u+j.val*t < 3*t; change u<t at ul; omega,?_⟩
  have cop : Nat.Coprime 5 t := (show Nat.Coprime 5 2 by decide).pow_right a |>.mul_right
    ((show Nat.Coprime 5 3 by decide).pow_right b)
  apply (Nat.modEq_and_modEq_iff_modEq_mul cop).mp
  constructor
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa only [cast_even_index,Nat.cast_add,Nat.cast_mul] using done
  · apply (ZMod.natCast_eq_natCast_iff ..).mp
    have old := (ZMod.natCast_eq_natCast_iff ..).mpr root
    change (polygonal (2*u) : ZMod t) = n at old
    simpa only [cast_even_index,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero] using old

end PracticalPentagonal

namespace PracticalPentagonal
open OMA.S_oeis_a373421

theorem five_sigma (a b : ℕ) : (∑ d ∈ (5*(2^a*3^b)).divisors, d) =
    6*(∑ i ∈ Finset.range (a+1), 2^i)*(∑ i ∈ Finset.range (b+1), 3^i) := by
  have A : Nat.Coprime 5 (2^a*3^b) :=
    ((show Nat.Coprime 5 2 by decide).pow_right a).mul_right ((show Nat.Coprime 5 3 by decide).pow_right b)
  have B : Nat.Coprime (2^a) (3^b) := Nat.Coprime.pow a b (by decide)
  rw [Nat.Coprime.sum_divisors_mul A,Nat.Coprime.sum_divisors_mul B,
    Nat.sum_divisors_prime_pow Nat.prime_two,Nat.sum_divisors_prime_pow Nat.prime_three,
    show (∑ d ∈ Nat.divisors 5,d)=6 by decide]
  ring

/-- A short interval for a pentagonal index ensures the practical cofactor is positive and small. -/
theorem five_window (a b n : ℕ) (ha : 1 ≤ a) (base : 5 ≤ 2^a*3^b)
    (cl : (n%5=0 ∧ ((2^a*3^b)%5=2 ∨ (2^a*3^b)%5=3)) ∨
          (n%5=2 ∧ ((2^a*3^b)%5=1 ∨ (2^a*3^b)%5=4)))
    (lo : 54*(2^a*3^b)^2 ≤ n)
    (hi : n ≤ (5*(2^a*3^b))*(∑ d ∈ (5*(2^a*3^b)).divisors, d)) :
    IsRepresentable n := by
  let t := 2^a*3^b
  have ht : 0<t := by dsimp [t]; positivity
  obtain ⟨v,hv,hr⟩ := five_lift a b n cl
  change v < 3*t at hv
  change 54*t^2 ≤ n at lo
  change n ≤ (5*t)*(∑ d ∈ (5*t).divisors, d) at hi
  have sq := Nat.pow_lt_pow_left hv (by decide : 2≠0)
  have pt : polygonal (2*v) < n := by
    rw [even_index]
    have le : v*(6*v-1) ≤ v*(6*v) := Nat.mul_le_mul_left _ (Nat.sub_le ..)
    nlinarith only [le,lo,sq]
  have div : 5*t ∣ n-polygonal (2*v) := (Nat.modEq_iff_dvd' pt.le).mp hr
  obtain ⟨q,hq⟩ := div
  have E : 5*t*q + polygonal (2*v) = n := by omega
  have D := practical_smooth a b ha
  have sig : t ≤ ∑ d ∈ t.divisors,d := Finset.single_le_sum (f:=fun i : ℕ => i)
    (fun _ _ => Nat.zero_le _) (Nat.mem_divisors_self _ ht.ne')
  have D5 : IsPractical (5*t) := by
    rw [Nat.mul_comm]; exact practical_mul D (by decide) (by change 5≤t at base; omega)
  have qpos : 0<q := by
    cases q with
    | zero =>
      have bad : polygonal (2*v)=n := by simpa using E
      exact (pt.ne bad).elim
    | succ q => exact Nat.succ_pos _
  have qle : q ≤ (∑ d ∈ (5*t).divisors,d) := Nat.le_of_mul_le_mul_left
    (le_trans (by omega : 5*t*q≤n) hi) (by positivity)
  exact ⟨5*t*q,2*v,practical_mul D5 qpos (by omega),E⟩

end PracticalPentagonal
namespace PracticalPentagonal
open OMA.S_oeis_a373421

private theorem four_mod (h : ℕ) : 4^h%5=1 ∨ 4^h%5=4 := by
  induction h with
  | zero => decide
  | succ h ih => rw [pow_succ,Nat.mul_mod]; rcases ih with e|e <;> rw [e] <;> decide

/-- Multiplication by powers of four preserves both the required pair spacing
and the lower bound on the divisor sum of each seed. -/
theorem scaled_window (a b s W h n : ℕ) (ha : 1≤a) (base : 5 ≤ s) (shape : 2^a*3^b=s)
    (weight : (∑ d ∈ (5*s).divisors, d)=W)
    (cl : (n%5=0 ∧ (s%5=2 ∨ s%5=3)) ∨ (n%5=2 ∧ (s%5=1 ∨ s%5=4)))
    (low : 54*s^2*16^h≤n) (high : n≤5*s*W*16^h) : IsRepresentable n := by
  let z := 4^h
  have zpos : 0<z := by dsimp [z]; positivity
  have zmod := four_mod h
  change z%5=1 ∨ z%5=4 at zmod
  have zs : z^2=16^h := by dsimp [z]; rw [← pow_mul,Nat.mul_comm h 2,pow_mul]; rfl
  have t : 2^(a+2*h)*3^b=z*s := by
    rw [pow_add,pow_mul,←shape]; dsimp [z]; ring
  apply five_window (a+2*h) b n (by omega)
  · rw [t]; exact base.trans (Nat.le_mul_of_pos_left _ zpos)
  · rw [t, Nat.mul_mod z s]
    rcases cl with ⟨N,S|S⟩|⟨N,S|S⟩ <;> rcases zmod with Z|Z <;> simp [N,S,Z]
  · rw [t]
    rw [←zs] at low
    convert low using 1; ring
  · rw [t]
    have H := sigma_mul_lower z (5*s) zpos (by omega)
    rw [weight,show z*(5*s)=5*(z*s) by ring] at H
    calc
      n ≤ 5*s*W*16^h := high
      _ = (5*(z*s))*(z*W) := by rw [←zs]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ H

private theorem annulus (A n : ℕ) (apos : 0<A) (large : A≤n) :
    ∃ h : ℕ, A*16^h≤n ∧ n < (16*A)*16^h := by
  let h := Nat.log 16 (n/A)
  have q : 0<n/A := Nat.div_pos large apos
  have L := Nat.pow_log_le_self 16 q.ne'
  have U := Nat.lt_pow_succ_log_self (by decide : 1<16) (n/A)
  refine ⟨h,?_,?_⟩
  · simpa [h,Nat.mul_comm] using (Nat.le_div_iff_mul_le apos).mp L
  · have B := (Nat.div_lt_iff_lt_mul apos).mp U
    change n < 16^(h+1)*A at B
    rw [pow_succ] at B
    convert B using 1; ring

theorem cover_2 (n : ℕ) (large : 3265173504≤n) (remainder : n%5=2) : IsRepresentable n := by
  obtain ⟨h,lower,upper⟩ := annulus 3265173504 n (by decide) large
  by_cases u0 : n≤5349576960*16^h
  · apply scaled_window 5 5 7776 137592 h n (by decide) (by decide) (by decide)
    · rw [show 7776=2^5*3^5 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 3265173504*16^h ≤ n; omega
    · change n ≤ 5349576960*16^h; omega
  by_cases u1 : n≤7357409280*16^h
  · apply scaled_window 10 2 9216 159666 h n (by decide) (by decide) (by decide)
    · rw [show 9216=2^10*3^2 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 4586471424*16^h ≤ n; omega
    · change n ≤ 7357409280*16^h; omega
  by_cases u2 : n≤11856339360*16^h
  · apply scaled_window 4 6 11664 203298 h n (by decide) (by decide) (by decide)
    · rw [show 11664=2^4*3^6 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 7346640384*16^h ≤ n; omega
    · change n ≤ 11856339360*16^h; omega
  by_cases u3 : n≤16970342400*16^h
  · apply scaled_window 9 3 13824 245520 h n (by decide) (by decide) (by decide)
    · rw [show 13824=2^9*3^3 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 10319560704*16^h ≤ n; omega
    · change n ≤ 16970342400*16^h; omega
  by_cases u4 : n≤25824096000*16^h
  · apply scaled_window 3 7 17496 295200 h n (by decide) (by decide) (by decide)
    · rw [show 17496=2^3*3^7 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 16529940864*16^h ≤ n; omega
    · change n ≤ 25824096000*16^h; omega
  by_cases u5 : n≤38463828480*16^h
  · apply scaled_window 8 4 20736 370986 h n (by decide) (by decide) (by decide)
    · rw [show 20736=2^8*3^4 by decide,five_sigma]; decide
    · exact Or.inr ⟨remainder,by decide⟩
    · change 23219011584*16^h ≤ n; omega
    · change n ≤ 38463828480*16^h; omega
  apply scaled_window 2 8 26244 413322 h n (by decide) (by decide) (by decide)
  · rw [show 26244=2^2*3^8 by decide,five_sigma]; decide
  · exact Or.inr ⟨remainder,by decide⟩
  · change 37192366944*16^h ≤ n; omega
  · change n ≤ 54236112840*16^h; omega

theorem cover_0 (n : ℕ) (large : 13060694016≤n) (remainder : n%5=0) : IsRepresentable n := by
  obtain ⟨h,lower,upper⟩ := annulus 13060694016 n (by decide) large
  by_cases u0 : n≤21568135680*16^h
  · apply scaled_window 6 5 15552 277368 h n (by decide) (by decide) (by decide)
    · rw [show 15552=2^6*3^5 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 13060694016*16^h ≤ n; omega
    · change n ≤ 21568135680*16^h; omega
  by_cases u1 : n≤29436825600*16^h
  · apply scaled_window 11 2 18432 319410 h n (by decide) (by decide) (by decide)
    · rw [show 18432=2^11*3^2 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 18345885696*16^h ≤ n; omega
    · change n ≤ 29436825600*16^h; omega
  by_cases u2 : n≤48190282560*16^h
  · apply scaled_window 5 6 23328 413154 h n (by decide) (by decide) (by decide)
    · rw [show 23328=2^5*3^6 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 29386561536*16^h ≤ n; omega
    · change n ≤ 48190282560*16^h; omega
  by_cases u3 : n≤67914547200*16^h
  · apply scaled_window 10 3 27648 491280 h n (by decide) (by decide) (by decide)
    · rw [show 27648=2^10*3^3 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 41278242816*16^h ≤ n; omega
    · change n ≤ 67914547200*16^h; omega
  by_cases u4 : n≤106739596800*16^h
  · apply scaled_window 4 7 34992 610080 h n (by decide) (by decide) (by decide)
    · rw [show 34992=2^4*3^7 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 66119763456*16^h ≤ n; omega
    · change n ≤ 106739596800*16^h; omega
  by_cases u5 : n≤154005857280*16^h
  · apply scaled_window 9 4 41472 742698 h n (by decide) (by decide) (by decide)
    · rw [show 41472=2^9*3^4 by decide,five_sigma]; decide
    · exact Or.inl ⟨remainder,by decide⟩
    · change 92876046336*16^h ≤ n; omega
    · change n ≤ 154005857280*16^h; omega
  apply scaled_window 3 8 52488 885690 h n (by decide) (by decide) (by decide)
  · rw [show 52488=2^3*3^8 by decide,five_sigma]; decide
  · exact Or.inl ⟨remainder,by decide⟩
  · change 148769467776*16^h ≤ n; omega
  · change n ≤ 232440483600*16^h; omega

end PracticalPentagonal

namespace OMA.R_oeis_a373421_R1_H2_R1_H2_R1
open OMA.S_oeis_a373421

/-- The finite ranges in the two split residue classes modulo 5. -/
def H1 : Prop := ∀ n : ℕ, 98000 < n →
  ((n%5=0 ∧ n < 13060694016) ∨ (n%5=2 ∧ n < 3265173504)) → IsRepresentable n

/-- The three remaining residue classes. -/
def H2 : Prop := ∀ n : ℕ, 98000 < n → (n%5=1 ∨ n%5=3 ∨ n%5=4) → IsRepresentable n

theorem main : H1 → H2 → OMA.R_oeis_a373421_R1_H2_R1.H2 := by
  intro small other n large
  by_cases zero : n%5=0
  · by_cases bound : n < 13060694016
    · exact small n large (Or.inl ⟨zero,bound⟩)
    · exact PracticalPentagonal.cover_0 n (by omega) zero
  by_cases two : n%5=2
  · by_cases bound : n < 3265173504
    · exact small n large (Or.inr ⟨two,bound⟩)
    · exact PracticalPentagonal.cover_2 n (by omega) two
  exact other n large (by omega)

end OMA.R_oeis_a373421_R1_H2_R1_H2_R1
