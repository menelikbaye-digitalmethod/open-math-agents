import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1

/-!
# Width and depth of branching shifts above the fixed core

A shift contributes one mark for each support child except its largest. A
mark is a pair (parent, child). Nested marks lie along a downward path, and
each successive marked child is at most the square root of the previous one.
Marks ending below the cutoff consume distinct small primes. The remaining
marks are bounded by the product of their width and depth. PR #40502 also
counts nonmaximum children and proves a local product bound. Its open steps
separate binary forks from higher forks. Here the open bounds concern
incomparable high branches and nesting along paths. The finite layer
argument follows Leon Mirsky; the number-theoretic starting point is the
unitary divisor formula of M. V. Subbarao and L. J. Warren.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2

open scoped Classical

/-- Bound families of mutually incomparable branching edges above the core. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1+q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ A : Finset (ℕ × ℕ), A ⊆ high →
        (∀ e ∈ A, ∀ f ∈ A, e ≠ f → ¬ Relation.ReflTransGen edge e.2 f.1) → A.card ≤ B

/-- Bound connected sequences of branching edges above the core with quadratic drop. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p^b.factorization p)
      let children := fun q => S.filter (fun r => r ∣ 1+q)
      let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
      let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
      let high := marked.filter (fun e => c < e.2)
      let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2*b) * (∏ p ∈ S, p) →
      ∀ l : List (ℕ × ℕ), (∀ e ∈ l, e ∈ high) →
        l.IsChain (fun e f => Relation.ReflTransGen edge e.2 f.1 ∧ f.2^2 ≤ e.2) → l.length ≤ B

theorem lesser_card (T : Finset ℕ) :
    (T.filter (fun r => ∃ s ∈ T, r < s)).card = T.card - 1 := by
  by_cases h : T.Nonempty
  · have eq : T.filter (fun r => ∃ s ∈ T, r < s) = T.erase (T.max' h) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hr, s, hs, hlt⟩
        exact ⟨(hlt.trans_le (T.le_max' s hs)).ne, hr⟩
      · rintro ⟨hne, hr⟩
        exact ⟨hr, T.max' h, T.max'_mem h, lt_of_le_of_ne (T.le_max' r hr) hne⟩
    rw [eq, Finset.card_erase_of_mem (T.max'_mem h)]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem fibre_card (S : Finset ℕ) (F : ℕ → Finset ℕ) :
    (S.biUnion (fun q => (F q).image (Prod.mk q))).card = ∑ q ∈ S, (F q).card := by
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro q _
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective q)
  · intro q _ z _ hqz
    apply Finset.disjoint_left.mpr
    rintro e he hf
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨s, _, eq⟩ := Finset.mem_image.mp hf
    exact hqz (congrArg Prod.fst eq).symm

theorem fibre_mem {S : Finset ℕ} {F : ℕ → Finset ℕ} {e : ℕ × ℕ}
    (h : e ∈ S.biUnion (fun q => (F q).image (Prod.mk q))) : e.1 ∈ S ∧ e.2 ∈ F e.1 := by
  obtain ⟨q, hq, hm⟩ := Finset.mem_biUnion.mp h
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
  exact ⟨hq,hr⟩

/-- Distinct child primes divide the shift jointly, so the smaller child's square is at most q. -/
theorem square_drop {q r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (hlt : r < s) (hd : r ∣ 1+q) (hsd : s ∣ 1+q) : r^2 ≤ q := by
  have cop := (Nat.coprime_primes hr hs).mpr hlt.ne
  have prod := Nat.le_of_dvd (by omega : 0 < 1+q) (cop.mul_dvd_of_dvd_of_dvd hd hsd)
  have strict := Nat.mul_lt_mul_of_pos_left hlt hr.pos
  simp only [pow_two]
  omega

/-- Odd support primes decrease along every shift edge. -/
theorem path_le {S : Finset ℕ} (lo : ∀ x ∈ S, 2 < x)
    (primes : ∀ x ∈ S, x.Prime) {x y : ℕ}
    (walk : Relation.ReflTransGen (fun z t => z ∈ S ∧ t ∈ S ∧ t ∣ 1+z) x y) :
    y ≤ x := by
  induction walk with
  | refl => rfl
  | @tail z t _ edge ih =>
    obtain ⟨hz, ht, k, hk⟩ := edge
    have tz : t ≤ z := by
      by_contra! hzt
      have htle := Nat.le_of_dvd (by omega : 0 < 1+z) (show t ∣ 1+z from ⟨k,hk⟩)
      have eq : t = z+1 := by omega
      have oz := (primes z hz).odd_of_ne_two (by have := lo z hz; omega)
      have ot := (primes t ht).odd_of_ne_two (by have := lo t ht; omega)
      obtain ⟨i, hi⟩ := oz
      obtain ⟨j, hj⟩ := ot
      omega
    exact tz.trans ih

/-- After k nested transitions the first child dominates the last to power 2^k. -/
theorem iterated_drop (f : ℕ → ℕ) (k : ℕ)
    (drop : ∀ i < k, (f (i+1))^2 ≤ f i) : (f k)^(2^k) ≤ f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih fun i hi => drop i (by omega)
    have step := Nat.pow_le_pow_left (drop k (by omega)) (2^k)
    rw [← pow_mul] at step
    simpa only [pow_succ, Nat.mul_comm (2^k) 2] using step.trans prev

/-- The demand estimate on the merged ancestor gives each simple child at most one parent. -/
theorem unique_parent {b u : ℕ} {S : Finset ℕ} (hb : b ≠ 0)
    (lo : ∀ x ∈ S, 2 < x) (prime : ∀ x ∈ S, x.Prime ∧ ¬ x ∣ b)
    (balance : u * (∏ x ∈ S, (1+x)) = (2*b) * (∏ x ∈ S, x))
    {r q p : ℕ} (hr : r ∈ S) (hq : q ∈ S) (hp : p ∈ S)
    (hqdiv : r ∣ 1+q) (hpdiv : r ∣ 1+p) : q = p := by
  have large := lo r hr
  have nodvd : ¬ r ∣ 2*b := by
    intro hd
    rcases (prime r hr).1.dvd_mul.mp hd with ht | hdiv
    · have := Nat.le_of_dvd (by decide : 0 < 2) ht
      omega
    · exact (prime r hr).2 hdiv
  have bu := mul_ne_zero (by decide : 2 ≠ (0:ℕ)) hb
  have divides : (∏ x ∈ S, (1+x)) ∣ (2*b) * ∏ x ∈ S, x := by
    rw [← balance]
    exact dvd_mul_left _ _
  have count := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget bu
    (fun x hx => (prime x hx).1) (d := fun x => 1+x) (fun _ _ => by omega)
    divides (prime r hr).1
  rw [Nat.factorization_eq_zero_of_not_dvd nodvd, if_pos hr, zero_add] at count
  exact Finset.card_le_one.mp count q (Finset.mem_filter.mpr ⟨hq,hqdiv⟩)
    p (Finset.mem_filter.mpr ⟨hp,hpdiv⟩)

/-- Edges with distinct small child labels inject into [0,c]. -/
theorem small_card (V : Finset (ℕ × ℕ)) (c : ℕ)
    (unique : ∀ e ∈ V, ∀ f ∈ V, e.2=f.2 → e.1=f.1) :
    (V.filter (fun e => e.2 ≤ c)).card ≤ c+1 := by
  have bound := Finset.card_le_card_of_injOn (s := V.filter (fun e => e.2 ≤ c))
    (t := Finset.range (c+1)) Prod.snd (by
      intro e he
      exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp he).2; omega)) (by
      intro e he f hf eq
      exact Prod.ext (unique e (Finset.mem_filter.mp he).1 f (Finset.mem_filter.mp hf).1 eq) eq)
  simpa using bound

/-- Remove all vertices without a predecessor. Every remaining chain extends by one. -/
theorem layer_bound {α : Type*} [DecidableEq α] (R : α → α → Prop) (V : Finset α)
    (W D : ℕ) (width : ∀ A ⊆ V, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ R x y) → A.card ≤ W)
    (depth : ∀ l : List α, (∀ x ∈ l, x ∈ V) → l.IsChain R → l.length ≤ D) :
    V.card ≤ D*W := by
  induction D generalizing V with
  | zero =>
    have empty : V = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have impossible := depth [x] (by simpa using hx) (.singleton _)
      simp at impossible
    simp [empty]
  | succ D ih =>
    let A := V.filter (fun x => ¬ ∃ y ∈ V, R y x)
    have subA : A ⊆ V := Finset.filter_subset ..
    have size := width A subA fun x hx y hy _ hxy =>
      (Finset.mem_filter.mp hy).2 ⟨x, subA hx, hxy⟩
    let U := V \ A
    have subU : U ⊆ V := Finset.sdiff_subset
    have deep (l : List α) (mem : ∀ x ∈ l, x ∈ U) (chain : l.IsChain R) :
        l.length ≤ D := by
      cases l with
      | nil => simp
      | cons x t =>
        have hx := Finset.mem_sdiff.mp (mem x (by simp))
        have pred : ∃ y ∈ V, R y x := by
          by_contra nope
          exact hx.2 (Finset.mem_filter.mpr ⟨hx.1, nope⟩)
        obtain ⟨y, hy, hyx⟩ := pred
        have ext := depth (y::x::t) (by
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hy
          · exact subU (mem z hz)) (List.isChain_cons_cons.mpr ⟨hyx, chain⟩)
        simpa only [List.length_cons, Nat.succ_le_succ_iff] using ext
    have smaller := ih U (fun T hT => width T (hT.trans subU)) deep
    have partition := Finset.card_sdiff_add_card_eq_card subA
    change U.card + A.card = V.card at partition
    rw [Nat.succ_mul, ← partition]
    exact Nat.add_le_add smaller size

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1.H2 := by
  intro h₁ h₂ c hc powerful
  obtain ⟨W, width⟩ := h₁ c hc powerful
  obtain ⟨D, depth⟩ := h₂ c hc powerful
  refine ⟨D*W+(c+1), ?_⟩
  intro a S b u ha hS sub prime bal
  let children := fun q => S.filter (fun r => r ∣ 1+q)
  let smaller := fun q => (children q).filter (fun r => ∃ s ∈ children q, r < s)
  let marked := S.biUnion (fun q => (smaller q).image (Prod.mk q))
  let high := marked.filter (fun e => c < e.2)
  let low := marked.filter (fun e => e.2 ≤ c)
  let edge := fun x y => x ∈ S ∧ y ∈ S ∧ y ∣ 1+x
  let nested := fun (e f : ℕ × ℕ) => Relation.ReflTransGen edge e.2 f.1
  have lo (t : ℕ) (ht : t ∈ S) : 2 < t := (Finset.mem_Icc.mp (sub ht)).1
  have data (e : ℕ × ℕ) (he : e ∈ marked) :
      e.1 ∈ S ∧ e.2 ∈ S ∧ e.2 ∣ 1+e.1 ∧ ∃ s ∈ S, s ∣ 1+e.1 ∧ e.2 < s := by
    obtain ⟨hq, hr⟩ := fibre_mem (F := smaller) he
    obtain ⟨hc', s, hs, hlt⟩ := Finset.mem_filter.mp hr
    exact ⟨hq, (Finset.mem_filter.mp hc').1, (Finset.mem_filter.mp hc').2, s,
      (Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2, hlt⟩
  have height (l : List (ℕ × ℕ)) (mem : ∀ e ∈ l, e ∈ high) (chain : l.IsChain nested) :
      l.length ≤ D := by
    apply depth a S ha hS sub prime bal l mem
    apply chain.imp_of_mem_imp
    intro e f _ hf path
    obtain ⟨_, hr, hd, s, hs, hsd, hlt⟩ := data f (Finset.mem_filter.mp (mem f hf)).1
    have sq := square_drop (prime _ hr).1 (prime _ hs).1 hlt hd hsd
    exact ⟨path, sq.trans (path_le lo (fun t ht => (prime t ht).1) path)⟩
  have big := layer_bound nested high W D (width a S ha hS sub prime bal) height
  have small : low.card ≤ c+1 := by
    apply small_card
    intro e he f hf eq
    have de := data e he
    have df := data f hf
    have hb : b ≠ 0 := mul_ne_zero (by positivity) hc.pos.ne'
    exact unique_parent hb lo prime bal de.2.1 de.1 df.1 de.2.2.1 (eq ▸ df.2.2.1)
  have partition : high.card + low.card = marked.card := by
    have h := Finset.card_filter_add_card_filter_not (s := marked) (p := fun e => c < e.2)
    simpa [high, low, not_lt] using h
  have count : marked.card = ∑ q ∈ S, ((children q).card - 1) := by
    rw [fibre_card]
    exact Finset.sum_congr rfl fun q _ => lesser_card (children q)
  rw [← count, ← partition]
  exact Nat.add_le_add big small

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2
