import OMAStatements.S_oeis_a374090

/-!
# OEIS A374090

Proof of David A. Corneth's formula for Seiichi Manyama's sequence. We count
positive ordered representations by the norm x² + xy + y², then minimize over
the exponents of primes congruent to one modulo three. The split-prime count
uses two explicit linear maps on the signed lattice and computes their overlap.
-/
namespace OMA.A374090Proof

open OMA.S_oeis_a374090

/-! ## Parity of the representation count -/

/-- Swapping the coordinates pairs up every representation off the diagonal.
There is one diagonal representation exactly at three times a positive square. -/
theorem odd_representations_iff (k : ℕ) :
    Odd (representations k) ↔ ∃ t : ℕ, 0 < t ∧ k = 3 * t ^ 2 := by
  let pairs := (((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k)).filter fun p =>
    p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = k)
  let diag := pairs.filter fun p => p.1 = p.2
  let off := pairs.filter fun p => ¬ p.1 = p.2
  have mem_pair (x y : ℕ) : (x, y) ∈ pairs ↔
      (1 ≤ x ∧ x ≤ k) ∧ (1 ≤ y ∧ y ≤ k) ∧ x ^ 2 + x*y + y^2 = k := by
    simp [pairs, and_assoc]
  have swap_mem (x y : ℕ) : (x, y) ∈ off ↔ (y, x) ∈ off := by
    simp only [off, Finset.mem_filter, mem_pair]
    constructor <;> rintro ⟨⟨hx, hy, h⟩, hne⟩ <;>
      exact ⟨⟨hy, hx, by nlinarith⟩, Ne.symm hne⟩
  have sides : (off.filter (fun p => p.1 < p.2)).card =
      (off.filter (fun p => ¬ p.1 < p.2)).card := by
    apply Finset.card_bijective Prod.swap (Equiv.prodComm ℕ ℕ).bijective
    rintro ⟨x, y⟩
    simp only [Finset.mem_filter, Prod.swap]
    rw [swap_mem x y]
    have hne (h : (y, x) ∈ off) : y ≠ x := (Finset.mem_filter.mp h).2
    grind
  have partition := off.card_filter_add_card_filter_not (fun p => p.1 < p.2)
  have total := pairs.card_filter_add_card_filter_not (fun p => p.1 = p.2)
  change diag.card + off.card = representations k at total
  have mem_diag (x y : ℕ) : (x,y) ∈ diag ↔
      x = y ∧ 0 < x ∧ k = 3 * x^2 := by
    simp only [diag, Finset.mem_filter, mem_pair]
    constructor
    · rintro ⟨⟨hx, _, hk⟩, rfl⟩
      exact ⟨rfl, hx.1, by nlinarith⟩
    · rintro ⟨rfl, hx, rfl⟩
      have hle : x ≤ 3 * x^2 := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]
      exact ⟨⟨⟨hx, hle⟩, ⟨hx, hle⟩, by ring⟩, rfl⟩
  by_cases h : ∃ t : ℕ, 0 < t ∧ k = 3 * t^2
  · obtain ⟨t, ht, hk⟩ := h
    have single : diag = {(t,t)} := by
      ext ⟨x,y⟩
      simp only [mem_diag, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, hx, hxk⟩
        have heq : x = t := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by omega)
        exact ⟨heq, heq⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, ht, hk⟩
    have one : diag.card = 1 := by simp [single]
    exact iff_of_true ⟨(off.filter fun p => p.1 < p.2).card, by omega⟩ ⟨t, ht, hk⟩
  · have empty : diag = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ hxy
      exact h ⟨x, (mem_diag x y |>.mp hxy).2⟩
    have zero : diag.card = 0 := by simp [empty]
    exact iff_of_false (by rintro ⟨w, hw⟩; omega) h

/-! ## Inert primes -/

private abbrev normForm (x y : ℕ) := x ^ 2 + x * y + y ^ 2

private def normPairs (k : ℕ) :=
  (((Finset.Icc 1 k) ×ˢ (Finset.Icc 1 k)).filter fun q => normForm q.1 q.2 = k)

private theorem mem_normPairs (x y k : ℕ) :
    (x, y) ∈ normPairs k ↔ 0 < x ∧ 0 < y ∧ normForm x y = k := by
  simp only [normPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  unfold normForm
  omega

private theorem normForm_scale (p x y : ℕ) :
    normForm (p*x) (p*y) = p^2 * normForm x y := by unfold normForm; ring

/-- A prime congruent to two modulo three can divide the norm only if it divides
both coordinates. -/
theorem inert_dvd_coordinates {p x y : ℕ} (hp : p.Prime) (hm : p % 3 = 2)
    (h : p ∣ x^2 + x*y + y^2) : p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have eqn := (ZMod.natCast_eq_zero_iff _ p).mpr h
  push_cast at eqn
  by_cases hy : (y : ZMod p) = 0
  · rw [hy] at eqn
    have hx : (x : ZMod p) = 0 := by simpa using eqn
    exact ⟨(ZMod.natCast_eq_zero_iff _ _).mp hx, (ZMod.natCast_eq_zero_iff _ _).mp hy⟩
  · let r := (x : ZMod p) / (y : ZMod p)
    have quad : r^2 + r + 1 = 0 := by
      dsimp [r]
      field_simp
      linear_combination eqn
    have cube : r^3 = 1 := by linear_combination (r-1)*quad
    have hr : r ≠ 0 := by rintro h0; simp [h0] at cube
    have fermat := ZMod.pow_card_sub_one_eq_one hr
    have exp : p-1 = 3*(p/3)+1 := by omega
    rw [exp, pow_succ, pow_mul, cube, one_pow, one_mul] at fermat
    rw [fermat] at quad
    have h3 : (3 : ZMod p) = 0 := by linear_combination quad
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd
    have := hp.two_le
    omega

/-- Scaling both coordinates accounts for every representation after multiplying
by the square of an inert prime. -/
theorem representations_inert_sq_mul {p : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (k : ℕ) :
    representations (p ^ 2 * k) = representations k := by
  change (normPairs (p^2*k)).card = (normPairs k).card
  symm
  apply Finset.card_bij (fun q _ => (p*q.1, p*q.2))
  · rintro ⟨x,y⟩ hxy
    obtain ⟨hx, hy, hk⟩ := (mem_normPairs ..).mp hxy
    exact (mem_normPairs ..).mpr ⟨Nat.mul_pos hp.pos hx, Nat.mul_pos hp.pos hy,
      by rw [normForm_scale, hk]⟩
  · rintro ⟨x,y⟩ _ ⟨u,v⟩ _ heq
    simpa [Prod.ext_iff, hp.ne_zero] using heq
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,heq⟩ := (mem_normPairs ..).mp huv
    have hd : p ∣ normForm u v := by rw [heq, sq]; exact dvd_mul_of_dvd_left (dvd_mul_right p p) k
    obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := inert_dvd_coordinates hp hm hd
    rw [normForm_scale] at heq
    exact ⟨(x,y), (mem_normPairs ..).mpr ⟨Nat.pos_of_mul_pos_left hu, Nat.pos_of_mul_pos_left hv,
      Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) heq⟩, rfl⟩

/-- A single factor of an inert prime precludes a representation. -/
theorem representations_inert_mul {p k : ℕ} (hp : p.Prime) (hm : p % 3 = 2) (hk : ¬p ∣ k) :
    representations (p*k) = 0 := by
  change (normPairs (p*k)).card = 0
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨u,v⟩ huv
  obtain ⟨_,_,heq⟩ := (mem_normPairs ..).mp huv
  have hd : p ∣ normForm u v := by rw [heq]; exact dvd_mul_right ..
  obtain ⟨⟨x,rfl⟩,⟨y,rfl⟩⟩ := inert_dvd_coordinates hp hm hd
  rw [normForm_scale, sq, mul_assoc] at heq
  exact hk ⟨_, (Nat.eq_of_mul_eq_mul_left hp.pos heq).symm⟩

/-! ## The ramified prime 3 and the half-open sector -/

section
open scoped Classical

abbrev sectorNorm (x y : ℕ) := x^2 + x*y + y^2

/-- Include the positive horizontal axis so the region contains exactly one
boundary ray of the sixty-degree sector. -/
def sector (k : ℕ) :=
  (((Finset.Icc 1 k) ×ˢ (Finset.Icc 0 k)).filter fun q => sectorNorm q.1 q.2 = k)

theorem mem_sector (x y k : ℕ) :
    (x, y) ∈ sector k ↔ 0 < x ∧ sectorNorm x y = k := by
  simp only [sector, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  have hx := Nat.le_self_pow (by decide : 2 ≠ 0) x
  have hy := Nat.le_self_pow (by decide : 2 ≠ 0) y
  dsimp [sectorNorm]
  omega

/-- Multiplication by an Eisenstein integer of norm three followed, when
necessary, by a sixty-degree rotation back into the half-open sector. -/
private def triple (q : ℕ × ℕ) : ℕ × ℕ :=
  let (a,b) := q
  if b < a then (a-b,a+2*b) else (2*a+b,b-a)

private theorem triple_equations (a b : ℕ) (ha : 0 < a) :
    let (u,v) := triple (a,b)
    0 < u ∧ sectorNorm u v = 3 * sectorNorm a b ∧
      (if u ≤ v then 3*a = 2*u+v ∧ 3*b+u = v
       else 3*a+v = u ∧ 3*b = u+2*v) := by
  by_cases h : b < a
  · have hdiff : a-b+b=a := by omega
    simp only [triple, h, if_true]
    rw [if_pos (show a-b ≤ a+2*b by omega)]
    refine ⟨by omega, ?_, by omega, by omega⟩
    unfold sectorNorm
    zify at *
    push_cast [Nat.cast_sub (by omega : b ≤ a)]
    ring
  · have hdiff : b-a+a=b := by omega
    simp only [triple, h, if_false]
    rw [if_neg (show ¬2*a+b ≤ b-a by omega)]
    refine ⟨by omega, ?_, by omega, by omega⟩
    unfold sectorNorm
    zify at *
    push_cast [Nat.cast_sub (by omega : a ≤ b)]
    ring

private theorem coords_mod_three {u v k : ℕ} (h : sectorNorm u v = 3*k) :
    u % 3 = v % 3 := by
  have hm := congrArg (fun t : ℕ => t % 3) h
  simp only [sectorNorm, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] at hm
  have hu := Nat.mod_lt u (by decide : 0 < 3)
  have hv := Nat.mod_lt v (by decide : 0 < 3)
  interval_cases a : u % 3 <;> interval_cases b : v % 3 <;> simp_all

private theorem triple_card (k : ℕ) : (sector (3*k)).card = (sector k).card := by
  symm
  apply Finset.card_bij (fun q _ => triple q)
  · rintro ⟨a,b⟩ hab
    obtain ⟨ha, hn⟩ := (mem_sector ..).mp hab
    generalize he : triple (a,b) = q
    obtain ⟨u,v⟩ := q
    have h := triple_equations a b ha
    rw [he] at h
    exact (mem_sector ..).mpr ⟨h.1, h.2.1.trans (by rw [hn])⟩
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have h := triple_equations a b ((mem_sector ..).mp hab).1
    have h' := triple_equations c d ((mem_sector ..).mp hcd).1
    change triple (a,b) = triple (c,d) at he
    rw [he] at h
    generalize hq : triple (c,d) = q at h h'
    obtain ⟨u,v⟩ := q
    simp only at h h'
    split at h <;> rename_i hcmp <;> simp [hcmp] at h' <;>
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hn⟩ := (mem_sector ..).mp huv
    have hm := coords_mod_three hn
    suffices ∃ a b, 0 < a ∧ triple (a,b) = (u,v) by
      obtain ⟨a,b,ha,he⟩ := this
      have h := triple_equations a b ha
      rw [he] at h
      exact ⟨(a,b), (mem_sector ..).mpr ⟨ha, by have := h.2.1; omega⟩, he⟩
    by_cases h : u ≤ v
    · let b := (v-u)/3
      have he : u+3*b = v := by dsimp [b]; omega
      refine ⟨u+b, b, by omega, ?_⟩
      simp [triple, show b < u+b by omega]
      omega
    · let a := (u-v)/3
      have he : v+3*a = u := by dsimp [a]; omega
      refine ⟨a, a+v, by omega, ?_⟩
      simp [triple]
      omega

theorem sector_card (k : ℕ) :
    (sector k).card = representations k + (if ∃ t : ℕ, 0 < t ∧ t^2=k then 1 else 0) := by
  classical
  have total := (sector k).card_filter_add_card_filter_not (fun q => 0 < q.2)
  have interior : ((sector k).filter (fun q => 0 < q.2)).card = representations k := by
    unfold representations
    congr 1
    ext ⟨x,y⟩
    simp [sector, sectorNorm, and_assoc, and_left_comm, and_comm]; omega
  rw [interior] at total
  by_cases hex : ∃ t : ℕ, 0 < t ∧ t^2=k
  · obtain ⟨t,ht,hk⟩ := hex
    have axis : ((sector k).filter (fun q => ¬0 < q.2)) = {(t,0)} := by
      ext ⟨x,y⟩
      simp only [Finset.mem_filter, mem_sector, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_,hxy⟩,hy⟩
        have : y=0 := by omega
        subst y
        simp [sectorNorm] at hxy
        exact ⟨Nat.pow_left_inj (by decide : 2 ≠ 0) |>.mp (hxy.trans hk.symm), rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨⟨ht, by simpa [sectorNorm] using hk⟩, by decide⟩
    rw [axis] at total
    simpa [show ∃ t : ℕ, 0 < t ∧ t^2=k from ⟨t,ht,hk⟩] using total.symm
  · have axis : ((sector k).filter (fun q => ¬0 < q.2)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨x,y⟩ hp
      obtain ⟨hxy,hy⟩ := Finset.mem_filter.mp hp
      obtain ⟨hx,hn⟩ := (mem_sector ..).mp hxy
      have : y=0 := by change ¬0 < y at hy; omega
      subst y
      exact hex ⟨x,hx,by simpa [sectorNorm] using hn⟩
    rw [axis] at total
    simpa [hex] using total.symm

/-- Including the one possible positive-axis point, multiplication by three
preserves the number of representations for every natural number. -/
theorem representations_three_mul (k : ℕ) :
    representations (3*k) + (if ∃ t : ℕ, 0 < t ∧ t^2=3*k then 1 else 0) =
    representations k + (if ∃ t : ℕ, 0 < t ∧ t^2=k then 1 else 0) := by
  simpa only [sector_card] using triple_card k

end

/-! ## Minimizing the split-prime part -/

private abbrev split (p : ℕ) := p.Prime ∧ p % 3 = 1

private theorem split_infinite : (Set.ofPred split).Infinite :=
  Nat.infinite_setOfPred_prime_modEq_one (by decide : 3 ≠ 0)

theorem splitPrime_spec (i : ℕ) : (splitPrime i).Prime ∧ splitPrime i % 3 = 1 :=
  Nat.nth_mem_of_infinite split_infinite i

private theorem split_mono : StrictMono splitPrime := Nat.nth_strictMono split_infinite

private def splitFactors (k : ℕ) := k.primeFactors.filter fun p => p % 3 = 1

/-- The product of one plus each split-prime exponent. -/
def splitMultiplicity (k : ℕ) : ℕ := ∏ p ∈ splitFactors k, (k.factorization p + 1)

/-- The part of the integer supported on primes congruent to one modulo three. -/
def splitPart (k : ℕ) : ℕ := ∏ p ∈ splitFactors k, p ^ k.factorization p

theorem f_attained {m : ℕ} (hm : 0 < m) :
    ∃ bs : List ℕ, bs.prod = m ∧ (∀ b ∈ bs, 2 ≤ b) ∧ primeProduct 0 bs = f m := by
  apply Nat.sInf_mem (s := {v : ℕ | ∃ bs : List ℕ, bs.prod=m ∧ (∀ b ∈ bs, 2 ≤ b) ∧ primeProduct 0 bs = v})
  by_cases h : m = 1
  · subst m
    exact ⟨1, [], by simp [primeProduct]⟩
  · exact ⟨_, [m], by simp, by simpa using (show 2 ≤ m by omega), rfl⟩

private theorem compress (qs : List ℕ) (e : ℕ → ℕ) (i : ℕ)
    (hs : qs.Pairwise (· < ·)) (hq : ∀ q ∈ qs, split q ∧ i ≤ Nat.count split q) :
    primeProduct i (qs.map fun p => e p + 1) ≤ (qs.map fun p => p ^ e p).prod := by
  induction qs generalizing i with
  | nil => simp [primeProduct]
  | cons q qs ih =>
    obtain ⟨hq', hi⟩ := hq q (by simp)
    have nthq : splitPrime (Nat.count split q) = q := Nat.nth_count hq'
    have hle : splitPrime i ≤ q := nthq ▸ split_mono.monotone hi
    obtain ⟨hlt,hs'⟩ := List.pairwise_cons.mp hs
    have tail := ih (i+1) hs' (by
      intro t ht
      obtain ⟨ht',_⟩ := hq t (by simp [ht])
      have ntht : splitPrime (Nat.count split t) = t := Nat.nth_count ht'
      have hlt' : Nat.count split q < Nat.count split t :=
        split_mono.lt_iff_lt.mp (by rw [nthq, ntht]; exact hlt _ ht)
      exact ⟨ht', by omega⟩)
    simpa [primeProduct] using Nat.mul_le_mul (Nat.pow_le_pow_left hle (e q)) tail

theorem f_le_splitPart (k : ℕ) : f (splitMultiplicity k) ≤ splitPart k := by
  let qs := (splitFactors k).sort (· ≤ ·)
  have prodEq (g : ℕ → ℕ) : (qs.map g).prod = ∏ q ∈ splitFactors k, g q := by
    simpa [qs] using (List.prod_toFinset g ((splitFactors k).sort_nodup (· ≤ ·))).symm
  have mem (q) (hq : q ∈ qs) : q.Prime ∧ q ∣ k ∧ k ≠ 0 ∧ q % 3 = 1 := by
    simpa [qs, splitFactors, Nat.mem_primeFactors, and_assoc] using hq
  have hc := compress qs k.factorization 0 ((splitFactors k).sortedLT_sort.pairwise) (by
    intro q hq
    obtain ⟨hp,_,_,hm⟩ := mem q hq
    exact ⟨⟨hp,hm⟩, by omega⟩)
  refine le_trans (Nat.sInf_le ⟨qs.map (fun p => k.factorization p+1), prodEq _, ?_, rfl⟩) ?_
  · intro b hb
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hb
    obtain ⟨hpp,hd,hn,_⟩ := mem p hp
    have h : k.factorization p ≠ 0 := by simp [Nat.factorization_eq_zero_iff, hpp, hd, hn]
    omega
  · rwa [prodEq] at hc

theorem splitPart_dvd {k : ℕ} (hk : k ≠ 0) : splitPart k ∣ k := by
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hk]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset ..)

theorem primeProduct_pos (i : ℕ) (bs : List ℕ) : 0 < primeProduct i bs := by
  induction bs generalizing i with
  | nil => simp [primeProduct]
  | cons b bs ih => exact Nat.mul_pos (pow_pos (splitPrime_spec i).1.pos _) (ih _)

/-- All prime factors come from the assigned indices, each used exactly once. -/
private theorem factor_index {i p : ℕ} {bs : List ℕ} (hp : p ∈ (primeProduct i bs).primeFactors) :
    ∃ j, i ≤ j ∧ p = splitPrime j := by
  induction bs generalizing i with
  | nil => simp [primeProduct] at hp
  | cons b bs ih =>
    rw [primeProduct, Nat.primeFactors_mul (pow_ne_zero _ (splitPrime_spec i).1.ne_zero)
      (primeProduct_pos _ _).ne'] at hp
    rcases Finset.mem_union.mp hp with hp | hp
    · by_cases h : b-1 = 0
      · simp [h] at hp
      · rw [Nat.primeFactors_prime_pow h (splitPrime_spec i).1, Finset.mem_singleton] at hp
        exact ⟨i, le_rfl, hp⟩
    · obtain ⟨j,hj,he⟩ := ih hp
      exact ⟨j, by omega, he⟩

theorem primeProduct_split {i p : ℕ} {bs : List ℕ} (hp : p ∈ (primeProduct i bs).primeFactors) :
    p % 3 = 1 := by
  obtain ⟨j,_,rfl⟩ := factor_index hp
  exact (splitPrime_spec j).2

theorem primeProduct_multiplicity (i : ℕ) (bs : List ℕ) (hb : ∀ b ∈ bs, 2 ≤ b) :
    splitMultiplicity (primeProduct i bs) = bs.prod := by
  induction bs generalizing i with
  | nil => simp [primeProduct, splitMultiplicity, splitFactors]
  | cons b bs ih =>
    let q := splitPrime i
    let t := primeProduct (i+1) bs
    have hq : q.Prime := (splitPrime_spec i).1
    have ht : t ≠ 0 := (primeProduct_pos _ _).ne'
    have he : b-1 ≠ 0 := by have := hb b (by simp); omega
    have hn : q ∉ t.primeFactors := by
      intro h
      obtain ⟨j,hj,h⟩ := factor_index h
      have := split_mono.injective h
      omega
    have hnd : ¬q ∣ t := by simpa [Nat.mem_primeFactors, hq, ht] using hn
    have factors : splitFactors (q^(b-1)*t) = insert q (splitFactors t) := by
      ext p
      simp [splitFactors, Nat.primeFactors_mul (pow_ne_zero _ hq.ne_zero) ht,
        Nat.primeFactors_prime_pow he hq, q]
      grind [splitPrime_spec]
    change splitMultiplicity (q^(b-1)*t) = b * bs.prod
    unfold splitMultiplicity
    rw [factors, Finset.prod_insert (by simp [splitFactors, hn])]
    have first : (q^(b-1)*t).factorization q + 1 = b := by
      simp [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) ht, hq.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd hnd]
      omega
    rw [first]
    congr 1
    rw [← ih (i+1) (by intro a ha; exact hb a (by simp [ha]))]
    apply Finset.prod_congr rfl
    intro p hp
    have hpq : p ≠ q := by
      intro eq
      exact hn (eq ▸ (Finset.mem_filter.mp hp).1)
    simp [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) ht, Nat.factorization_pow,
      hq.factorization, hpq.symm, t]

private theorem splitFactors_mul_nonsplit {p k : ℕ} (hp : p.Prime) (hm : p % 3 ≠ 1) (hk : 0 < k) :
    splitFactors (p*k) = splitFactors k := by
  ext r
  simp [splitFactors, Nat.primeFactors_mul hp.ne_zero hk.ne', hp.primeFactors]
  grind

private theorem exponent_mul_nonsplit {p k r : ℕ} (hp : p.Prime) (hm : p % 3 ≠ 1)
    (hk : 0 < k) (hr : r ∈ splitFactors k) : (p*k).factorization r = k.factorization r := by
  have hrm := (Finset.mem_filter.mp hr).2
  have hne : p ≠ r := by rintro rfl; exact hm hrm
  simp [Nat.factorization_mul hp.ne_zero hk.ne',hp.factorization,hne]

theorem splitMultiplicity_mul_nonsplit {p k : ℕ} (hp : p.Prime) (hm : p % 3 ≠ 1) (hk : 0 < k) :
    splitMultiplicity (p*k) = splitMultiplicity k := by
  unfold splitMultiplicity
  rw [splitFactors_mul_nonsplit hp hm hk]
  exact Finset.prod_congr rfl fun r hr => by rw [exponent_mul_nonsplit hp hm hk hr]

private theorem odd_finset_prod {s : Finset ℕ} (g : ℕ → ℕ) :
    Odd (s.prod g) ↔ ∀ p ∈ s, Odd (g p) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih => simp [Finset.prod_insert hp, Nat.odd_mul, ih]

theorem odd_splitMultiplicity_iff_square {k : ℕ} (hk : 0 < k)
    (hs : ∀ p ∈ k.primeFactors, p % 3 = 1) : Odd (splitMultiplicity k) ↔ IsSquare k := by
  have hf : splitFactors k = k.primeFactors := Finset.filter_true_of_mem hs
  rw [splitMultiplicity, hf, odd_finset_prod]
  constructor
  · intro h
    conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hk.ne']
    apply Finset.isSquare_prod
    intro p hp
    have := h p hp
    obtain ⟨e, he⟩ : Even (k.factorization p) := by rw [Nat.odd_iff] at this; rw [Nat.even_iff]; omega
    exact ⟨p^e, by rw [he, pow_add]⟩
  · rintro ⟨t,rfl⟩ p _
    have ht : t ≠ 0 := by rintro rfl; simp at hk
    rw [Nat.factorization_mul ht ht]
    exact ⟨t.factorization p, by simp; omega⟩

theorem f_properties {m : ℕ} (hm : 0 < m) :
    0 < f m ∧ (∀ p ∈ (f m).primeFactors, p % 3 = 1) ∧
    splitMultiplicity (f m) = m ∧ (IsSquare (f m) ↔ Odd m) := by
  obtain ⟨bs, hprod, hb, he⟩ := f_attained hm
  have hpos := he ▸ primeProduct_pos 0 bs
  have hs : ∀ p ∈ (f m).primeFactors, p % 3 = 1 := by
    rw [← he]
    exact fun _ hp => primeProduct_split hp
  have hmult : splitMultiplicity (f m) = m := by rw [← he, primeProduct_multiplicity _ _ hb, hprod]
  exact ⟨hpos, hs, hmult, by rw [← odd_splitMultiplicity_iff_square hpos hs, hmult]⟩

theorem splitMultiplicity_eq_card_divisors {k : ℕ} (hk : 0 < k)
    (hs : ∀ p ∈ k.primeFactors, p % 3 = 1) : splitMultiplicity k = k.divisors.card := by
  rw [Nat.card_divisors hk.ne', splitMultiplicity, show splitFactors k = k.primeFactors from
    Finset.filter_true_of_mem hs]

/-! ## From the count to the least represented integer -/

/-- For positive k, this adds the unique boundary representation when k is square. -/
def correctedCount (k : ℕ) : ℕ := representations k + if IsSquare k then 1 else 0

private theorem axis_iff {k : ℕ} (hk : 0 < k) : (∃ t : ℕ, 0 < t ∧ t^2=k) ↔ IsSquare k := by
  rw [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨t,_,rfl⟩
    exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    refine ⟨t, ?_, rfl⟩
    by_contra! h
    have ht : t = 0 := Nat.eq_zero_of_le_zero h
    simp [ht] at hk

private theorem corrected_three {k : ℕ} (hk : 0 < k) : correctedCount (3*k) = correctedCount k := by
  simpa only [axis_iff hk, axis_iff (Nat.mul_pos (by decide : 0 < 3) hk), correctedCount]
    using representations_three_mul k

private theorem prime_sq_mul_square {p k : ℕ} (hp : p.Prime) :
    IsSquare (p^2*k) ↔ IsSquare k := by
  simp only [isSquare_iff_exists_sq]
  constructor
  · rintro ⟨t,he⟩
    have hd : p ∣ t^2 := by rw [← he, sq, mul_assoc]; exact dvd_mul_right ..
    obtain ⟨u,rfl⟩ := hp.dvd_of_dvd_pow hd
    rw [mul_pow] at he
    exact ⟨u, Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) he⟩
  · rintro ⟨u,rfl⟩
    exact ⟨p*u, (mul_pow ..).symm⟩

private theorem three_mul_square_not_square {k : ℕ} (hk : 0 < k) (hs : IsSquare k) :
    ¬IsSquare (3*k) := by
  obtain ⟨t,rfl⟩ := hs.exists_sq
  rintro ⟨u, he⟩
  have hu : u ≠ 0 := by
    rintro rfl
    have hpos : 0 < 3*t^2 := by positivity
    rw [he] at hpos
    exact (Nat.lt_irrefl 0) hpos
  have h := congrArg (fun n : ℕ => n.factorization 3) he
  simp [Nat.factorization_mul (by decide : 3 ≠ 0) hk.ne', Nat.factorization_mul hu hu,
    Nat.factorization_pow, (by decide : Nat.Prime 3).factorization_self] at h
  omega

/-- The remaining counting identity only concerns products of primes congruent
to one modulo three. The empty product k = 1 is included. -/
def SplitCountIdentity : Prop := ∀ k : ℕ, 0 < k →
    (∀ p ∈ k.primeFactors, p % 3 = 1) → correctedCount k = splitMultiplicity k

private theorem count_of_positive (hSplit : SplitCountIdentity) (k : ℕ) (hk : 0 < k)
    (hc : 0 < correctedCount k) : correctedCount k = splitMultiplicity k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hs : ∀ p ∈ k.primeFactors, p % 3 = 1
    · exact hSplit k hk hs
    push Not at hs
    obtain ⟨p,hp,hm⟩ := hs
    obtain ⟨prime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨t,rfl⟩ := hd
    have ht : 0 < t := Nat.pos_of_mul_pos_left hk
    have hlt : t < p*t := by simpa using Nat.mul_lt_mul_of_pos_right prime.one_lt ht
    by_cases h3 : p = 3
    · subst p
      rw [corrected_three ht] at hc ⊢
      rw [splitMultiplicity_mul_nonsplit (by decide : Nat.Prime 3) hm ht]
      exact ih _ hlt ht hc
    have h2 : p % 3 = 2 := by
      have hn : p % 3 ≠ 0 := by
        intro h
        rcases (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
      omega
    by_cases hd : p ∣ t
    · obtain ⟨a,rfl⟩ := hd
      have ha : 0 < a := Nat.pos_of_mul_pos_left ht
      have hlt' : a < p*(p*a) := (by simpa using Nat.mul_lt_mul_of_pos_right prime.one_lt ha : a < p*a).trans hlt
      have he : correctedCount (p*(p*a)) = correctedCount a := by
        rw [← mul_assoc, ← sq]
        simp only [correctedCount, representations_inert_sq_mul prime h2, prime_sq_mul_square prime]
      rw [he] at hc ⊢
      rw [splitMultiplicity_mul_nonsplit prime hm ht, splitMultiplicity_mul_nonsplit prime hm ha]
      exact ih _ hlt' ha hc
    · have hns : ¬IsSquare (p*t) := by
        rintro ⟨u,hu⟩
        have hd' : p ∣ u^2 := by rw [sq, ← hu]; exact dvd_mul_right ..
        obtain ⟨v,rfl⟩ := prime.dvd_of_dvd_pow hd'
        have eq : p*t=p*(p*v^2) := by rw [hu]; ring
        exact hd ⟨v^2, Nat.eq_of_mul_eq_mul_left prime.pos eq⟩
      simp [correctedCount, representations_inert_mul prime h2 hd, hns] at hc

/-- The exact registered theorem follows from the counting identity on the
split-prime part. -/
theorem main_of_splitCountIdentity (hSplit : SplitCountIdentity) :
    type_of% @OMA.S_oeis_a374090.main := by
  intro n
  by_cases hz : n = 0
  · subst n
    simp only [if_true]
    exact ⟨by decide, fun k _ => Nat.zero_le k⟩
  simp only [if_neg hz]
  have hn : 0 < n := by omega
  obtain ⟨hf, hs, hm, hsq⟩ := f_properties hn
  have hcount := (hSplit _ hf hs).trans hm
  have hkpos {k : ℕ} (hk : representations k = n) : 0 < k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    exact hz (hk.symm.trans (by decide))
  have hmult {k : ℕ} (hk : representations k = n) : correctedCount k = splitMultiplicity k :=
    count_of_positive hSplit k (hkpos hk) (by unfold correctedCount; omega)
  by_cases ho : Odd n
  · rw [if_pos ho]
    have hsquare := hsq.mpr ho
    have h3 := corrected_three hf
    have hns := three_mul_square_not_square hf hsquare
    refine ⟨?_, ?_⟩
    · simp only [correctedCount, if_neg hns, if_pos hsquare] at h3 hcount
      change representations (3 * f n) = n
      omega
    · intro k hk
      change representations k = n at hk
      have oddR : Odd (representations k) := hk.symm ▸ ho
      obtain ⟨t,ht,rfl⟩ := (odd_representations_iff k).mp oddR
      have hpos : 0 < t^2 := pow_pos ht _
      have hns := three_mul_square_not_square hpos ((isSquare_iff_exists_sq _).mpr ⟨t,rfl⟩)
      have h := hmult hk
      simp only [correctedCount, if_neg hns, add_zero, hk,
        splitMultiplicity_mul_nonsplit (by decide : Nat.Prime 3) (by decide) hpos] at h
      exact Nat.mul_le_mul_left 3 (h ▸ (f_le_splitPart (t^2)).trans
        (Nat.le_of_dvd hpos (splitPart_dvd hpos.ne')))
  · rw [if_neg ho]
    have hnext : Odd (n+1) := Nat.odd_add_one.mpr ho
    obtain ⟨hf', hs', hm', hsq'⟩ := f_properties (Nat.succ_pos n)
    have hcount' := (hSplit _ hf' hs').trans hm'
    simp only [correctedCount, if_neg (hsq.not.mpr ho), add_zero] at hcount
    change correctedCount (f (n+1)) = n+1 at hcount'
    simp only [correctedCount, if_pos (hsq'.mpr hnext)] at hcount'
    refine ⟨?_, ?_⟩
    · change representations (min (f n) (f (n+1))) = n
      rcases le_total (f n) (f (n+1)) with h | h
      · rwa [min_eq_left h]
      · rw [min_eq_right h]; omega
    · intro k hk
      change representations k = n at hk
      have h := hmult hk
      have hle := (f_le_splitPart k).trans (Nat.le_of_dvd (hkpos hk) (splitPart_dvd (hkpos hk).ne'))
      by_cases hsqu : IsSquare k
      · simp only [correctedCount, if_pos hsqu, hk] at h
        exact min_le_of_right_le (h ▸ hle)
      · simp only [correctedCount, if_neg hsqu, add_zero, hk] at h
        exact min_le_of_left_le (h ▸ hle)

/-! ## Signed lattice points and the six rotations -/

abbrev latticeNorm (q : ℤ × ℤ) : ℤ := q.1^2 + q.1*q.2 + q.2^2

/-- All signed representations of the same integer, including the six unit rotations. -/
noncomputable def lattice (k : ℕ) : Finset (ℤ × ℤ) :=
  let box := Finset.Icc (-(2*(k : ℤ)+1)) (2*k+1)
  (box ×ˢ box).filter fun q => latticeNorm q = k

theorem mem_lattice (q : ℤ × ℤ) (k : ℕ) : q ∈ lattice k ↔ latticeNorm q = k := by
  rcases q with ⟨x,y⟩
  simp only [lattice, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, latticeNorm]
  constructor
  · exact And.right
  · intro h
    have hx : 3*x^2 ≤ 4*(k : ℤ) := by nlinarith [sq_nonneg (x+2*y)]
    have hy : 3*y^2 ≤ 4*(k : ℤ) := by nlinarith [sq_nonneg (2*x+y)]
    have bound (v : ℤ) (hv : 3*v^2 ≤ 4*(k : ℤ)) : -(2*(k : ℤ)+1) ≤ v ∧ v ≤ 2*k+1 := by
      constructor <;> nlinarith [sq_nonneg (v-1),sq_nonneg (v+1)]
    exact ⟨⟨bound x hx,bound y hy⟩, h⟩

private def turn (i : Fin 6) (a b : ℤ) : ℤ × ℤ :=
  ![(a,b),(-b,a+b),(-a-b,a),(-a,-b),(b,-a-b),(a+b,-a)] i

private theorem turn_norm (i : Fin 6) (a b : ℤ) : latticeNorm (turn i a b) = latticeNorm (a,b) := by
  fin_cases i <;> norm_num [turn, latticeNorm, Matrix.cons_val_succ] <;> ring

private theorem turn_unique {i j : Fin 6} {a b c d : ℤ}
    (ha : 0<a) (hb : 0≤b) (hc : 0<c) (hd : 0≤d)
    (h : turn i a b = turn j c d) : i=j ∧ a=c ∧ b=d := by
  fin_cases i <;> fin_cases j <;>
    simp [turn, Prod.ext_iff] at h ⊢ <;> omega

private theorem exists_turn (x y : ℤ) (hn : x≠0 ∨ y≠0) :
    ∃ (i : Fin 6) (a b : ℤ), 0<a ∧ 0≤b ∧ turn i a b = (x,y) := by
  by_cases h1 : 0<x <;> by_cases h2 : 0≤y <;> by_cases h3 : 0<x+y <;>
    by_cases h0 : x+y=0 <;> by_cases h4 : x=0 <;> by_cases h5 : y=0 <;> try omega
  all_goals first
      | exact ⟨0,x,y,by omega,by omega,rfl⟩
      | exact ⟨1,x+y,-x,by omega,by omega,by simp [turn]⟩
      | exact ⟨2,y,-x-y,by omega,by omega,by simp [turn]; omega⟩
      | exact ⟨3,-x,-y,by omega,by omega,by simp [turn]⟩
      | exact ⟨4,-x-y,x,by omega,by omega,by simp [turn]⟩
      | exact ⟨5,-y,x+y,by omega,by omega,by simp [turn]⟩

theorem lattice_card {k : ℕ} (hk : 0 < k) : (lattice k).card = 6*correctedCount k := by
  classical
  have he : ((Finset.univ : Finset (Fin 6)) ×ˢ sector k).card = (lattice k).card := by
    apply Finset.card_bij (fun q _ => turn q.1 q.2.1 q.2.2)
    · rintro ⟨i,a,b⟩ h
      obtain ⟨_,hn⟩ := (mem_sector ..).mp (Finset.mem_product.mp h).2
      rw [mem_lattice,turn_norm]
      dsimp [latticeNorm]
      dsimp [sectorNorm] at hn
      exact_mod_cast hn
    · rintro ⟨i,a,b⟩ h₁ ⟨j,c,d⟩ h₂ heq
      have ha := ((mem_sector ..).mp (Finset.mem_product.mp h₁).2).1
      have hc := ((mem_sector ..).mp (Finset.mem_product.mp h₂).2).1
      obtain ⟨hij,hab,hcd⟩ := turn_unique (by exact_mod_cast ha) (Int.natCast_nonneg b)
        (by exact_mod_cast hc) (Int.natCast_nonneg d) heq
      exact Prod.ext hij (Prod.ext (by exact_mod_cast hab) (by exact_mod_cast hcd))
    · rintro ⟨x,y⟩ hxy
      have hn := (mem_lattice ..).mp hxy
      have hne : x≠0 ∨ y≠0 := by
        by_contra! h
        simp [latticeNorm,h.1,h.2] at hn
        omega
      obtain ⟨i,a,b,ha,hb,he⟩ := exists_turn x y hne
      have ha' := Int.toNat_of_nonneg ha.le
      have hb' := Int.toNat_of_nonneg hb
      refine ⟨(i,a.toNat,b.toNat),Finset.mem_product.mpr ⟨Finset.mem_univ _,(mem_sector ..).mpr ⟨by omega,?_⟩⟩,
        by simpa [ha',hb'] using he⟩
      rw [← he, turn_norm] at hn
      exact_mod_cast (show (a.toNat : ℤ)^2+a.toNat*b.toNat+(b.toNat : ℤ)^2=k by simpa [ha',hb',latticeNorm] using hn)
  simpa [sector_card,axis_iff hk,correctedCount] using he.symm

/-! ## Finding a representation of each split prime -/

private abbrev zNorm (x y : ℤ) := x^2+x*y+y^2

/-- The two isotropic lines modulo a split prime have slopes r and -1-r. -/
theorem split_roots {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ r : ZMod p, r ≠ -1-r ∧ ∀ z : ZMod p, z^2+z+1=0 ↔ z=r ∨ z= -1-r := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hdiv : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]
    exact ⟨p/3, by omega⟩
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card 3 hdiv
  let r : ZMod p := u
  have cube : r^3=1 := by
    have h := congrArg (fun z : (ZMod p)ˣ => (z : ZMod p)) (hu ▸ pow_orderOf_eq_one u : u^3=1)
    simpa [r] using h
  have hn : r ≠ 1 := by
    intro h
    have he : u=1 := Units.ext h
    simp [he] at hu
  have quad : r^2+r+1=0 := by
    have prod : (r-1)*(r^2+r+1)=0 := by linear_combination cube
    exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨r, ?_, fun z => ?_⟩
  · intro he
    have hthree : (3 : ZMod p)=0 := by linear_combination 4*quad - (2*r+1)*(he)
    have hpd := (ZMod.natCast_eq_zero_iff 3 p).mp hthree
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hpd with h | h <;> have := hp.two_le <;> omega
  · have id : z^2+z+1=(z-r)*(z-(-1-r)) := by linear_combination quad
    rw [id, mul_eq_zero, sub_eq_zero, sub_eq_zero]

private theorem prime_ne_sq {p : ℕ} (hp : p.Prime) (t : ℕ) : p ≠ t^2 := by
  intro h
  have hd : t ∣ p := h ▸ dvd_pow_self t (by decide : 2 ≠ 0)
  rcases (Nat.dvd_prime hp).mp hd with ht | ht
  · simp [ht] at h
    exact hp.ne_one h
  · rw [ht] at h
    nlinarith [hp.two_le]

private theorem bounded_sector {x y s : ℤ} (hx : -s ≤ x ∧ x ≤ s) (hy : -s ≤ y ∧ y ≤ s) :
    ∃ u v : ℕ, (u : ℤ) ≤ s ∧ (v : ℤ) ≤ s ∧ zNorm u v = zNorm x y := by
  suffices ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a ≤ s ∧ b ≤ s ∧ zNorm a b = zNorm x y by
    obtain ⟨a,b,ha,hb,has,hbs,he⟩ := this
    exact ⟨a.toNat,b.toNat,by simpa [ha] using has,by simpa [hb] using hbs,by simpa [ha,hb] using he⟩
  by_cases ha : 0 ≤ x
  · by_cases hb : 0 ≤ y
    · exact ⟨x,y,ha,hb,hx.2,hy.2,rfl⟩
    · by_cases h : 0 ≤ x+y
      · exact ⟨x+y,-y,h,by omega,by omega,by omega,by unfold zNorm; ring⟩
      · exact ⟨x,-(x+y),ha,by omega,by omega,by omega,by unfold zNorm; ring⟩
  · by_cases hb : 0 ≤ y
    · by_cases h : 0 ≤ x+y
      · exact ⟨-x,x+y,by omega,h,by omega,by omega,by unfold zNorm; ring⟩
      · exact ⟨-(x+y),y,by omega,hb,by omega,by omega,by unfold zNorm; ring⟩
    · exact ⟨-x,-y,by omega,by omega,by omega,by omega,by unfold zNorm; ring⟩

/-- A pigeonhole argument in the square of side floor(sqrt p) produces a
nonzero norm below 3p. The inert-prime obstruction excludes 2p. -/
theorem split_prime_has_positive_norm {p : ℕ} (hp : p.Prime) (hm : p % 3 = 1) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2+u*v+v^2=p := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,_,hr⟩ := split_roots hp hm
  have quad := (hr r).2 (Or.inl rfl)
  let grid := Fin (p.sqrt+1) × Fin (p.sqrt+1)
  let slope (q : grid) : ZMod p := (q.1.val : ZMod p)-r*q.2.val
  have hcard : Fintype.card (ZMod p) < Fintype.card grid := by
    simpa [grid, sq] using Nat.lt_succ_sqrt' p
  obtain ⟨⟨a,b⟩,⟨c,d⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt slope hcard
  let x : ℤ := (a.val : ℤ)-c.val
  let y : ℤ := (b.val : ℤ)-d.val
  have hx : -(p.sqrt : ℤ) ≤ x ∧ x ≤ p.sqrt := by dsimp [x]; have := a.isLt; have := c.isLt; omega
  have hy : -(p.sqrt : ℤ) ≤ y ∧ y ≤ p.sqrt := by dsimp [y]; have := b.isLt; have := d.isLt; omega
  have nz : x ≠ 0 ∨ y ≠ 0 := by
    by_contra! h
    apply hne
    exact Prod.ext (show a=c from Fin.ext (by dsimp [x] at h; omega))
      (show b=d from Fin.ext (by dsimp [y] at h; omega))
  have hsl : (x : ZMod p) = r * (y : ZMod p) := by
    dsimp [x,y]
    push_cast
    dsimp [slope] at he
    linear_combination he
  obtain ⟨u,v,hu,hv,heq⟩ := bounded_sector hx hy
  let n := u^2+u*v+v^2
  have eqI : (n : ℤ) = zNorm x y := by exact_mod_cast heq
  have hmod : (n : ZMod p) = 0 := by
    have h := congrArg (fun z : ℤ => (z : ZMod p)) eqI
    push_cast [zNorm] at h
    rw [h, hsl]
    linear_combination (y : ZMod p)^2*quad
  have hd := (ZMod.natCast_eq_zero_iff n p).mp hmod
  have npos : 0 < n := by
    by_contra! h
    have e0 : zNorm x y=0 := by omega
    unfold zNorm at e0
    have hxy : x^2+y^2 ≤ 0 := by nlinarith [sq_nonneg (x+y)]
    rcases nz with nx | ny
    · nlinarith [sq_pos_of_ne_zero nx, sq_nonneg y]
    · nlinarith [sq_nonneg x, sq_pos_of_ne_zero ny]
  have bound : n < 3*p := by
    have hsq := lt_of_le_of_ne (Nat.sqrt_le' p) (prime_ne_sq hp p.sqrt).symm
    have hu' : u ≤ p.sqrt := by exact_mod_cast hu
    have hv' : v ≤ p.sqrt := by exact_mod_cast hv
    dsimp [n]
    nlinarith [Nat.pow_le_pow_left hu' 2, Nat.pow_le_pow_left hv' 2, Nat.mul_le_mul hu' hv']
  obtain ⟨j,hj⟩ := hd
  have jpos : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ npos)
  have jlt : j < 3 := by
    rw [hj, mul_comm 3 p] at bound
    exact (Nat.mul_lt_mul_left hp.pos).mp bound
  have notTwo : j ≠ 2 := by
    intro h
    have h2 : 2 ∣ n := ⟨p, by rw [hj,h,mul_comm]⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := inert_dvd_coordinates (by decide : Nat.Prime 2) (by decide) h2
    have hn : n = 4*(a^2+a*b+b^2) := by dsimp [n]; rw [ha,hb]; ring
    have hp2 : 2 ∣ p := ⟨a^2+a*b+b^2, by rw [h] at hj; omega⟩
    rcases (Nat.dvd_prime hp).mp hp2 with ht | ht <;> omega
  have jone : j=1 := by omega
  have normeq : n=p := by simpa [jone] using hj
  have upos : 0 < u := by
    by_contra! h
    have hu0 : u=0 := by omega
    exact prime_ne_sq hp v (by simpa [n,hu0] using normeq.symm)
  have vpos : 0 < v := by
    by_contra! h
    have hv0 : v=0 := by omega
    exact prime_ne_sq hp u (by simpa [n,hv0] using normeq.symm)
  exact ⟨u,v,upos,vpos,normeq⟩

/-! ## Counting split prime powers by the overlap of two images -/

private abbrev scaleZ (p : ℤ) (z : ℤ × ℤ) : ℤ × ℤ := (p*z.1,p*z.2)

private def times (a b : ℤ) (z : ℤ × ℤ) : ℤ × ℤ :=
  (a*z.1-b*z.2, b*z.1+(a+b)*z.2)

private theorem times_norm (a b : ℤ) (z : ℤ × ℤ) :
    latticeNorm (times a b z) = latticeNorm (a,b)*latticeNorm z := by
  simp only [latticeNorm,times]
  ring

private theorem times_cancel (a b : ℤ) (z : ℤ × ℤ) :
    times (a+b) (-b) (times a b z) = scaleZ (latticeNorm (a,b)) z := by
  ext <;> simp [times,latticeNorm] <;> ring

private theorem times_cancel' (a b : ℤ) (z : ℤ × ℤ) :
    times a b (times (a+b) (-b) z) = scaleZ (latticeNorm (a,b)) z := by
  ext <;> simp [times,latticeNorm] <;> ring

private theorem scale_inj {p : ℤ} (hp : p ≠ 0) : Function.Injective (scaleZ p) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa [Prod.ext_iff,scaleZ,hp] using h

private theorem times_inj {a b : ℤ} (hp : latticeNorm (a,b) ≠ 0) :
    Function.Injective (times a b) := by
  intro x y h
  apply scale_inj hp
  simpa only [times_cancel] using congrArg (times (a+b) (-b)) h

private abbrev line {p : ℕ} (a b : ZMod p) (z : ℤ × ℤ) :=
    a*(z.2 : ZMod p)-b*(z.1 : ZMod p)=0

private theorem image_iff {p k : ℕ} (hp : p.Prime) {a b : ℤ}
    (hn : latticeNorm (a,b) = p) (ha : (a : ZMod p) ≠ 0) (z : ℤ × ℤ) :
    z ∈ (lattice k).image (times a b) ↔ z ∈ lattice (p*k) ∧ line (p:=p) a b z := by
  let : Fact p.Prime := ⟨hp⟩
  have pp : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hnorm : (a : ZMod p)^2+a*b+(b : ZMod p)^2=0 := by
    have h := congrArg (fun t : ℤ => (t : ZMod p)) hn
    simpa [latticeNorm] using h
  constructor
  · rintro hz
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨(mem_lattice ..).mpr (by rw [times_norm,hn,(mem_lattice ..).mp hw]; push_cast; rfl), ?_⟩
    unfold line times
    push_cast
    linear_combination (w.2 : ZMod p)*hnorm
  · rintro ⟨hz,hl⟩
    have hy : (p : ℤ) ∣ -b*z.1+a*z.2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      push_cast
      linear_combination hl
    have hx : (p : ℤ) ∣ (a+b)*z.1+b*z.2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      push_cast
      apply (mul_eq_zero.mp (show (a : ZMod p)*((a+b)*(z.1 : ZMod p)+b*z.2)=0 by
        linear_combination (z.1 : ZMod p)*hnorm+(b : ZMod p)*hl)).resolve_left ha
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    have hinv : times (a+b) (-b) z = scaleZ p (u,v) := by
      ext <;> simp [times] <;> linarith
    have hscale : times a b (scaleZ p (u,v)) = scaleZ p (times a b (u,v)) := by
      ext <;> simp [times] <;> ring
    have he : times a b (u,v) = z := by
      apply scale_inj pp
      rw [← hscale, ← hinv, times_cancel', hn]
    apply Finset.mem_image.mpr
    refine ⟨(u,v), (mem_lattice ..).mpr ?_, he⟩
    have h := (mem_lattice ..).mp hz
    rw [← he,times_norm,hn,Nat.cast_mul] at h
    exact mul_left_cancel₀ pp h

private noncomputable def overlap (p k : ℕ) := (lattice (p*k)).filter fun z =>
  (p : ℤ) ∣ z.1 ∧ (p : ℤ) ∣ z.2

/-- The two conjugate factors of a split prime cover the norm-pk lattice.
Their overlap is exactly the set of vectors with both coordinates divisible by p. -/
private theorem recurrence {p : ℕ} (hp : p.Prime) (hm : p%3=1) (k : ℕ) :
    (lattice (p*k)).card + (overlap p k).card = 2*(lattice k).card := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,ha,hb,hn⟩ := split_prime_has_positive_norm hp hm
  have hsum : a+b < p := by
    nlinarith [Nat.le_self_pow (by decide : 2≠0) a, Nat.le_self_pow (by decide : 2≠0) b, Nat.mul_pos ha hb]
  have nonzero {t : ℕ} (ht : 0<t) (htp : t<p) : (t : ZMod p) ≠ 0 :=
    fun h => (not_le.mpr htp) (Nat.le_of_dvd ht ((ZMod.natCast_eq_zero_iff ..).mp h))
  have ha' := nonzero ha (by omega : a<p)
  have hb' := nonzero hb (by omega : b<p)
  have hsum' : (a : ZMod p)+b ≠ 0 := by exact_mod_cast nonzero (by omega : 0<a+b) hsum
  have hne : (a : ZMod p) ≠ b := by
    intro h
    have he : a=b := by
      simpa [Nat.mod_eq_of_lt (by omega : a<p),Nat.mod_eq_of_lt (by omega : b<p)]
        using (ZMod.natCast_eq_natCast_iff' ..).mp h
    subst b
    have h : p=3*a^2 := by nlinarith
    simp [h] at hm
  have det : (a : ZMod p)^2-(b : ZMod p)^2 ≠ 0 := by
    rw [sq_sub_sq]
    exact mul_ne_zero hsum' (sub_ne_zero.mpr hne)
  have hab : latticeNorm ((a : ℤ),(b : ℤ))=p := by dsimp [latticeNorm]; exact_mod_cast hn
  have hba : latticeNorm ((b : ℤ),(a : ℤ))=p := by dsimp [latticeNorm]; exact_mod_cast (by nlinarith : b^2+b*a+a^2=p)
  let A := (lattice k).image (times a b)
  let B := (lattice k).image (times b a)
  have hA (z) : z ∈ A ↔ z ∈ lattice (p*k) ∧ line (p:=p) a b z := by simpa [A] using image_iff hp hab (by simpa using ha') z
  have hB (z) : z ∈ B ↔ z ∈ lattice (p*k) ∧ line (p:=p) b a z := by simpa [B] using image_iff hp hba (by simpa using hb') z
  have hquad : (a : ZMod p)^2+a*b+(b : ZMod p)^2=0 := by
    simpa using congrArg (fun t : ℕ => (t : ZMod p)) hn
  have hun : A ∪ B = lattice (p*k) := by
    ext z
    rw [Finset.mem_union,hA,hB]
    constructor
    · tauto
    · intro hz
      have zz := congrArg (fun n : ℤ => (n : ZMod p)) ((mem_lattice ..).mp hz)
      simp [latticeNorm] at zz
      have lines : ((a : ZMod p)*z.2-b*z.1)*(b*z.2-a*z.1)=0 := by
        linear_combination (a : ZMod p)*b*zz-(z.1 : ZMod p)*z.2*hquad
      rcases mul_eq_zero.mp lines with h | h
      · exact Or.inl ⟨hz,h⟩
      · exact Or.inr ⟨hz,h⟩
  have hint : A ∩ B = overlap p k := by
    ext z
    simp only [Finset.mem_inter,hA,hB,overlap,Finset.mem_filter,
      ← ZMod.intCast_zmod_eq_zero_iff_dvd, line]
    constructor
    · rintro ⟨⟨hz,hx⟩,_,hy⟩
      refine ⟨hz, (mul_eq_zero.mp ?_).resolve_left det, (mul_eq_zero.mp ?_).resolve_left det⟩
      · linear_combination (b : ZMod p)*hx-(a : ZMod p)*hy
      · linear_combination (a : ZMod p)*hx-(b : ZMod p)*hy
    · rintro ⟨hz,hx,hy⟩
      simp [hz,hx,hy]
  have h := Finset.card_union_add_card_inter A B
  rw [hun,hint,show A.card=(lattice k).card from Finset.card_image_of_injective _ (times_inj (hab ▸ (by exact_mod_cast hp.ne_zero))),
    show B.card=(lattice k).card from Finset.card_image_of_injective _ (times_inj (hba ▸ (by exact_mod_cast hp.ne_zero)))] at h
  omega

private theorem scale_norm (p : ℤ) (z : ℤ × ℤ) :
    latticeNorm (scaleZ p z) = p^2*latticeNorm z := by simp only [latticeNorm]; ring

private theorem overlap_empty {p t : ℕ} (hp : p.Prime) (ht : ¬p ∣ t) :
    overlap p t = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x,y⟩ h
  obtain ⟨hz,⟨u,rfl⟩,⟨v,rfl⟩⟩ := Finset.mem_filter.mp h
  have he := (mem_lattice ..).mp hz
  change latticeNorm (scaleZ p (u,v)) = ((p*t : ℕ) : ℤ) at he
  rw [scale_norm, sq, mul_assoc, Nat.cast_mul] at he
  have h := mul_left_cancel₀ (show (p : ℤ) ≠ 0 by exact_mod_cast hp.ne_zero) he
  exact ht (by exact_mod_cast (show (p : ℤ) ∣ (t : ℤ) from ⟨_,h.symm⟩))

private theorem overlap_card {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (overlap p (p*t)).card = (lattice t).card := by
  have pp : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have he : overlap p (p*t) = (lattice t).image (scaleZ p) := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨hz,⟨u,rfl⟩,⟨v,rfl⟩⟩ := Finset.mem_filter.mp h
      have hn := (mem_lattice ..).mp hz
      change latticeNorm (scaleZ p (u,v)) = ((p*(p*t) : ℕ) : ℤ) at hn
      rw [scale_norm,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← sq] at hn
      exact Finset.mem_image.mpr ⟨(u,v),(mem_lattice ..).mpr (mul_left_cancel₀ (pow_ne_zero 2 pp) hn),rfl⟩
    · intro h
      obtain ⟨⟨u,v⟩,hu,heq⟩ := Finset.mem_image.mp h
      rw [← heq]
      exact Finset.mem_filter.mpr ⟨(mem_lattice ..).mpr (by rw [scale_norm,(mem_lattice ..).mp hu]; push_cast; ring),
        ⟨u,rfl⟩,⟨v,rfl⟩⟩
  rw [he, Finset.card_image_of_injective _ (scale_inj pp)]

/-- At a split prime, each increment in the exponent adds one copy of the
count at the coprime part. -/
theorem lattice_split_power {p t : ℕ} (hp : p.Prime) (hm : p%3=1) (ht : ¬ p ∣ t) (e : ℕ) :
    (lattice (p^e*t)).card = (e+1)*(lattice t).card := by
  induction e using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have h := recurrence hp hm t
    simpa [overlap_empty hp ht] using h
  | more e h₀ h₁ =>
    have h := recurrence hp hm (p*(p^e*t))
    rw [overlap_card hp] at h
    have h₁' : (lattice (p*(p^e*t))).card=(e+2)*(lattice t).card := by
      simpa only [pow_succ',mul_assoc] using h₁
    rw [h₀,h₁'] at h
    simp only [pow_succ',mul_assoc]
    nlinarith

theorem splitCountIdentity_proved : SplitCountIdentity := by
  intro k hk hs
  rw [splitMultiplicity_eq_card_divisors hk hs]
  induction k using Nat.recOnPrimePow with
  | zero => omega
  | one => decide
  | prime_pow_mul t p e hp hnd he ih =>
    have ht : 0 < t := Nat.pos_of_mul_pos_left hk
    have hfac := Nat.primeFactors_mul (pow_ne_zero e hp.ne_zero) ht.ne'
    rw [Nat.primeFactors_prime_pow he.ne' hp] at hfac
    have hmod := hs p (hfac ▸ Finset.mem_union_left _ (Finset.mem_singleton_self p))
    have htail := ih ht (fun q h => hs q (hfac ▸ Finset.mem_union_right _ h))
    have hcnt := lattice_split_power hp hmod hnd e
    rw [lattice_card hk,lattice_card ht,htail] at hcnt
    have hcop : (p^e).Coprime t := (hp.coprime_iff_not_dvd.mpr hnd).pow_left e
    have hdiv : (p^e).divisors.card=e+1 := by
      rw [Nat.card_divisors (pow_ne_zero _ hp.ne_zero), Nat.primeFactors_prime_pow he.ne' hp,
        Finset.prod_singleton, Nat.factorization_pow_self hp]
    rw [hcop.card_divisors_mul, hdiv]
    nlinarith

end OMA.A374090Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a374090.main :=
  OMA.A374090Proof.main_of_splitCountIdentity OMA.A374090Proof.splitCountIdentity_proved
