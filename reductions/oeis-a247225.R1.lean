import OMAStatements.S_oeis_a247225

namespace OMA.R_oeis_a247225_R1
open OMA.S_oeis_a247225

/-- A missing mixed-prime value can find two adjacent values coprime to it
arbitrarily far along the sequence. -/
def H1 : Prop := ∀ m : ℕ, 1 < m →
  (¬ ∃ p e : ℕ, p.Prime ∧ m = p^e) → (∀ i, 1 ≤ i → a i ≠ m) →
  ∀ N, ∃ i ≥ N, Nat.Coprime m (a i) ∧ Nat.Coprime m (a (i+1))

/-- The designated position in each block of three remains even. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Even (a (3*n-1))


section


private lemma terms_length (n : ℕ) : (terms n).length = n + 4 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [terms, List.length_cons, ih]

private lemma reverse_terms_succ (n : ℕ) :
    (terms (n+1)).reverse = (terms n).reverse ++ [next (terms n)] := by
  simp [terms]

private lemma reverse_terms_prefix {n m : ℕ} (h : n ≤ m) :
    (terms n).reverse <+: (terms m).reverse := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih =>
    rw [reverse_terms_succ]
    exact ih.trans (List.prefix_append ..)

private lemma reverse_terms_getD {n m i : ℕ} (h : n ≤ m) (hi : i < n+4) :
    (terms m).reverse.getD i 0 = (terms n).reverse.getD i 0 := by
  obtain ⟨tail,he⟩ := reverse_terms_prefix h
  rw [← he, List.getD_append]
  simpa [terms_length] using hi

private lemma a_from_terms {n k : ℕ} (hn : 1 ≤ n) (hkn : n ≤ k+4) :
    a n = (terms k).reverse.getD (n-1) 0 := by
  unfold a
  rcases le_total n k with h | h
  · symm
    exact reverse_terms_getD h (by omega)
  · exact reverse_terms_getD h (by omega)

private lemma a_at_next (k : ℕ) : a (k+5) = next (terms k) := by
  rw [a_from_terms (k := k+1) (by omega) (by omega),reverse_terms_succ,
    List.getD_append_right]
  · simp [terms_length]
  · simp [terms_length]

private lemma a_from_front (k i : ℕ) (hi : i < k+4) :
    (terms k).getD i 0 = a (k+4-i) := by
  rw [a_from_terms (k := k) (by omega) (by omega), List.getD_reverse]
  · rw [terms_length, show k+4-1-(k+4-i-1)=i by omega]
  · rw [terms_length]; omega

private lemma a_one : a 1 = 1 := by
  rw [a_from_terms (k := 0) (by decide) (by decide)]
  rfl

private def Admissible (l : List ℕ) (m : ℕ) : Prop :=
  0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 2 0) ∧
    Nat.Coprime m (l.getD 0 0 * l.getD 1 0)

private lemma next_le {l : List ℕ} {m : ℕ} (h : Admissible l m) : next l ≤ m :=
  Nat.sInf_le h

private lemma next_spec {l : List ℕ} (h : ∃ m, Admissible l m) : Admissible l (next l) :=
  Nat.sInf_mem h

private lemma member_le_sum {x : ℕ} {l : List ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rcases List.mem_cons.mp hx with h | h
    · simp [h]
    · exact (ih h).trans (by simp)

private lemma make_candidate {l : List ℕ} (h₂ : 1 < l.getD 2 0)
    (hc₀ : Nat.Coprime (l.getD 2 0) (l.getD 0 0))
    (hc₁ : Nat.Coprime (l.getD 2 0) (l.getD 1 0))
    (hpos : ∀ x ∈ l, 0 < x) (hlen : 3 ≤ l.length) : ∃ m, Admissible l m := by
  obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (l.sum+1)
  have bound (i : ℕ) (hi : i < l.length) : l.getD i 0 < p := by
    have hm : l.getD i 0 ∈ l := by rw [List.getD_eq_getElem _ 0 hi]; exact List.getElem_mem _
    exact lt_of_le_of_lt (member_le_sum hm) (by omega)
  have pos (i : ℕ) (hi : i < l.length) : 0 < l.getD i 0 := by
    apply hpos
    rw [List.getD_eq_getElem _ 0 hi]
    exact List.getElem_mem _
  have cp (i : ℕ) (hi : i < l.length) : Nat.Coprime p (l.getD i 0) := by
    apply pp.coprime_iff_not_dvd.mpr
    intro hd
    exact (not_le_of_gt (bound i hi)) (Nat.le_of_dvd (pos i hi) hd)
  refine ⟨p*l.getD 2 0, Nat.mul_pos pp.pos (by omega), ?_, ?_, ?_⟩
  · intro hm
    have hm' := member_le_sum hm
    have hl : p ≤ p*l.getD 2 0 := by simpa using Nat.mul_le_mul_left p (show 1 ≤ l.getD 2 0 by omega)
    omega
  · rw [Nat.gcd_eq_right (dvd_mul_left _ _)]
    exact h₂
  · exact ((cp 0 (by omega)).mul_right (cp 1 (by omega))).mul_left (hc₀.mul_right hc₁)

private structure Valid (l : List ℕ) : Prop where
  positive : ∀ x ∈ l, 0 < x
  nodup : l.Nodup
  gt₀ : 1 < l.getD 0 0
  gt₁ : 1 < l.getD 1 0
  gt₂ : 1 < l.getD 2 0
  co₀₁ : Nat.Coprime (l.getD 0 0) (l.getD 1 0)
  co₀₂ : Nat.Coprime (l.getD 0 0) (l.getD 2 0)
  co₁₂ : Nat.Coprime (l.getD 1 0) (l.getD 2 0)

private lemma terms_valid (n : ℕ) : Valid (terms n) := by
  induction n with
  | zero =>
    constructor
    · intro x hx
      simp [terms] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide
    all_goals decide
  | succ n ih =>
    have h := next_spec (make_candidate ih.gt₂ ih.co₀₂.symm ih.co₁₂.symm
      ih.positive (by rw [terms_length]; omega))
    rcases h with ⟨hp,hn,hd,hc⟩
    have hgt : 1 < next (terms n) := by
      by_contra! h
      have he : next (terms n) = 1 := by omega
      simpa [he] using hd
    rw [terms]
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | h
      · exact hp
      · exact ih.positive x h
    · exact List.nodup_cons.mpr ⟨hn,ih.nodup⟩
    · exact hgt
    · exact ih.gt₀
    · exact ih.gt₁
    · exact (Nat.coprime_mul_iff_right.mp hc).1
    · exact (Nat.coprime_mul_iff_right.mp hc).2
    · exact ih.co₀₁

private lemma valid_next (k : ℕ) : Admissible (terms k) (next (terms k)) := by
  have h := terms_valid k
  exact next_spec (make_candidate h.gt₂ h.co₀₂.symm h.co₁₂.symm h.positive
    (by rw [terms_length]; omega))

private lemma a_positive {n : ℕ} (hn : 1 ≤ n) : 0 < a n := by
  rw [a_from_terms (k := n) hn (by omega)]
  have hi : n-1 < (terms n).reverse.length := by simp [terms_length]; omega
  have hm : (terms n).reverse.getD (n-1) 0 ∈ (terms n).reverse := by
    rw [List.getD_eq_getElem _ 0 hi]
    exact List.getElem_mem _
  exact (terms_valid n).positive _ (List.mem_reverse.mp hm)

private lemma a_injective : Set.InjOn a {n | 1 ≤ n} := by
  intro i hi j hj he
  change 1 ≤ i at hi
  change 1 ≤ j at hj
  let k := max i j
  have hik : i ≤ k := le_max_left _ _
  have hjk : j ≤ k := le_max_right _ _
  rw [a_from_terms (k := k) hi (by omega), a_from_terms (k := k) hj (by omega)] at he
  have hil : i-1 < (terms k).reverse.length := by simpa [terms_length] using (show i-1 < k+4 by omega)
  have hjl : j-1 < (terms k).reverse.length := by simpa [terms_length] using (show j-1 < k+4 by omega)
  rw [List.getD_eq_getElem _ 0 hil, List.getD_eq_getElem _ 0 hjl] at he
  have hn := List.nodup_reverse.mpr (terms_valid k).nodup
  have h := (List.Nodup.getElem_inj_iff hn).mp he
  omega

private lemma mem_terms_iff {m k : ℕ} :
    m ∈ terms k ↔ ∃ i, 1 ≤ i ∧ i ≤ k+4 ∧ a i = m := by
  constructor
  · intro hm
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm)
    have hil : i < k+4 := by simpa [terms_length] using hi
    refine ⟨i+1,by omega,by omega,?_⟩
    rw [a_from_terms (k := k) (by omega) (by omega), show i+1-1=i by omega,
      List.getD_eq_getElem _ 0 hi, he]
  · rintro ⟨i,h₀,h₁,rfl⟩
    rw [← List.mem_reverse]
    have hi : i-1 < (terms k).reverse.length := by simpa [terms_length] using (show i-1 < k+4 by omega)
    rw [a_from_terms (k := k) h₀ h₁, List.getD_eq_getElem _ 0 hi]
    exact List.getElem_mem _

private lemma terms_front (k : ℕ) :
    (terms k).getD 0 0 = a (k+4) ∧ (terms k).getD 1 0 = a (k+3) ∧
      (terms k).getD 2 0 = a (k+2) := by
  refine ⟨?_,?_,?_⟩
  · simpa using a_from_front k 0 (by omega)
  · simpa [show k+4-1 = k+3 by omega] using a_from_front k 1 (by omega)
  · simpa [show k+4-2 = k+2 by omega] using a_from_front k 2 (by omega)

private lemma eventually_exceeds (B : ℕ) : ∃ N, 5 ≤ N ∧ ∀ i ≥ N, B < a i := by
  let L : Set ℕ := {i | 1 ≤ i ∧ a i ≤ B}
  have hs : a '' L ⊆ Set.Iic B := by
    rintro _ ⟨i,hi,rfl⟩
    exact hi.2
  have hL : L.Finite := ((Set.finite_Iic B).subset hs).of_finite_image
    (a_injective.mono fun _ hi => hi.1)
  obtain ⟨m,hm⟩ := hL.bddAbove
  refine ⟨m+5,by omega,fun i hi => ?_⟩
  by_contra! h
  have him := hm (show i ∈ L from ⟨by omega,h⟩)
  omega

private lemma gcd_large_of_prime {p m c : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hpm : p ∣ m) (hpc : p ∣ c) : 1 < Nat.gcd m c :=
  hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hpm hpc))

private lemma unbounded_prime_factors (B : ℕ) :
    ∃ q i : ℕ, q.Prime ∧ B < q ∧ 1 ≤ i ∧ q ∣ a i := by
  by_contra! hb
  obtain ⟨q,hq,hqP⟩ := Nat.exists_infinite_primes (B+1)
  have noQ (i : ℕ) (hi : 1 ≤ i) : ¬ q ∣ a i := hb q i hqP (by omega) hi
  obtain ⟨N,_,hN⟩ := eventually_exceeds (q*B)
  have hg := terms_valid N
  obtain ⟨h₀,h₁,h₂⟩ := terms_front N
  obtain ⟨p,hp,hpD⟩ := Nat.exists_prime_and_dvd (show (terms N).getD 2 0 ≠ 1 by
    have := hg.gt₂; omega)
  have hpB : p ≤ B := by
    by_contra! h
    exact hb p (N+2) hp h (by omega) (h₂ ▸ hpD)
  have hco : Nat.Coprime p ((terms N).getD 0 0 * (terms N).getD 1 0) :=
    (hg.co₀₂.symm.mul_right hg.co₁₂.symm).coprime_dvd_left hpD
  have hqco : Nat.Coprime q ((terms N).getD 0 0 * (terms N).getD 1 0) :=
    (hqP.coprime_iff_not_dvd.mpr (by rw [h₀]; exact noQ (N+4) (by omega))).mul_right
      (hqP.coprime_iff_not_dvd.mpr (by rw [h₁]; exact noQ (N+3) (by omega)))
  have hpq : 0 < q*p := Nat.mul_pos hqP.pos hp.pos
  have hnew : q*p ∉ terms N := by
    intro hm
    obtain ⟨i,hi,_,he⟩ := mem_terms_iff.mp hm
    exact noQ i hi (he ▸ dvd_mul_right q p)
  have hchoice : Admissible (terms N) (q*p) :=
    ⟨hpq,hnew,gcd_large_of_prime hp hpq (dvd_mul_left p q) hpD,hqco.mul_left hco⟩
  have he := next_le hchoice
  rw [← a_at_next] at he
  exact (not_le_of_gt (hN (N+5) (by omega))) (he.trans (Nat.mul_le_mul_left q hpB))

private lemma prime_divides_late {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∃ i ≥ N, 1 ≤ i ∧ p ∣ a i := by
  by_contra! hn
  let B := (terms N).sum
  let w := p^(B+1)
  have hBw : B < w := by
    dsimp [w]
    exact (Nat.lt_succ_self B).trans (Nat.lt_pow_self hp.one_lt)
  have hwp : p ∣ w := dvd_pow_self p (by omega)
  obtain ⟨q,j,hq,hqw,hj,hja⟩ := unbounded_prime_factors w
  let first : Set ℕ := {i | 1 ≤ i ∧ q ∣ a i}
  let m := sInf first
  have hm : m ∈ first := Nat.sInf_mem ⟨j,hj,hja⟩
  have hmge : N+5 ≤ m := by
    by_contra! h
    have hz : a m ∈ terms N := mem_terms_iff.mpr ⟨m,hm.1,by omega,rfl⟩
    have hlt := (Nat.le_of_dvd (a_positive hm.1) hm.2).trans (member_le_sum hz)
    change q ≤ B at hlt
    omega
  let k := m-5
  have hkm : k+5 = m := by dsimp [k]; omega
  have hkN : N ≤ k := by omega
  have noQ : ∀ x ∈ terms k, ¬ q ∣ x := by
    intro x hx hd
    obtain ⟨i,hi,hik,he⟩ := mem_terms_iff.mp hx
    have hmle : m ≤ i := Nat.sInf_le (show i ∈ first from ⟨hi,he.symm ▸ hd⟩)
    omega
  obtain ⟨t,ht⟩ := hm.2
  have hnt : next (terms k) = q*t := by rw [← a_at_next,hkm,ht]
  have htpos : 0 < t := by
    have hpos := a_positive hm.1
    rw [ht] at hpos
    exact Nat.pos_of_ne_zero fun hz => by simp [hz] at hpos
  rcases valid_next k with ⟨_,_,hg,hc⟩
  obtain ⟨r,hr,hgd⟩ := Nat.exists_prime_and_dvd (show
    Nat.gcd (next (terms k)) ((terms k).getD 2 0) ≠ 1 by omega)
  have hrn := hgd.trans (Nat.gcd_dvd_left _ _)
  have hrc := hgd.trans (Nat.gcd_dvd_right _ _)
  have hrcmem : (terms k).getD 2 0 ∈ terms k := by
    rw [List.getD_eq_getElem _ 0 (by rw [terms_length]; omega)]
    exact List.getElem_mem _
  rw [hnt,hr.dvd_mul] at hrn
  have hrt : r ∣ t := by
    apply hrn.resolve_left
    intro h
    have he : r=q := (Nat.dvd_prime hq).mp h |>.resolve_left hr.ne_one
    exact noQ _ hrcmem (he ▸ hrc)
  have htco : Nat.Coprime t ((terms k).getD 0 0 * (terms k).getD 1 0) :=
    hc.of_dvd_left (by rw [hnt]; exact dvd_mul_left t q)
  obtain ⟨he₀,he₁,_⟩ := terms_front k
  have hpco : Nat.Coprime p ((terms k).getD 0 0 * (terms k).getD 1 0) := by
    rw [he₀,he₁]
    exact (hp.coprime_iff_not_dvd.mpr (hn _ (by omega) (by omega))).mul_right
      (hp.coprime_iff_not_dvd.mpr (hn _ (by omega) (by omega)))
  have hnew : w*t ∉ terms k := by
    intro hz
    obtain ⟨i,hi,hik,hei⟩ := mem_terms_iff.mp hz
    by_cases hNi : N ≤ i
    · exact hn i hNi hi (hei.symm ▸ hwp.trans (dvd_mul_right w t))
    · have hB : w*t ≤ B := member_le_sum (mem_terms_iff.mpr ⟨i,hi,by omega,hei⟩)
      have hwlt : w ≤ w*t := by simpa using Nat.mul_le_mul_left w (show 1 ≤ t by omega)
      omega
  have hwpos : 0 < w := by omega
  have hprod := Nat.mul_pos hwpos htpos
  have had : Admissible (terms k) (w*t) :=
    ⟨hprod,hnew,gcd_large_of_prime hr hprod (hrt.trans (dvd_mul_left t w)) hrc,
      (hpco.pow_left (B+1)).mul_left htco⟩
  have hl := next_le had
  rw [hnt] at hl
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hqw htpos)) hl

/-- Unlike existence of every composite, every prime power follows from the local rule. -/
theorem appears_prime_power (p e : ℕ) (hp : p.Prime) : ∃ j, 1 ≤ j ∧ a j = p^e := by
  rcases eq_or_ne e 0 with rfl | he
  · exact ⟨1,by decide,by simpa using a_one⟩
  by_contra! hz
  obtain ⟨N,hN,hbig⟩ := eventually_exceeds (p^e)
  obtain ⟨i,hi,hi₀,hid⟩ := prime_divides_late hp N
  let k := i-2
  have hki : k+2 = i := by dsimp [k]; omega
  obtain ⟨_,_,hl⟩ := terms_front k
  have hd : p ∣ (terms k).getD 2 0 := by rwa [hl,hki]
  have hnew : p^e ∉ terms k := by
    intro h
    obtain ⟨j,hj,_,heq⟩ := mem_terms_iff.mp h
    exact hz j hj heq
  have hv := terms_valid k
  have hco := (hv.co₀₂.symm.mul_right hv.co₁₂.symm).of_dvd_left hd
  have hpos := pow_pos hp.pos e
  have had : Admissible (terms k) (p^e) :=
    ⟨hpos,hnew,gcd_large_of_prime hp hpos (dvd_pow_self p he) hd,hco.pow_left e⟩
  have heq := next_le had
  rw [← a_at_next] at heq
  exact (not_le_of_gt (hbig (k+5) (by omega))) heq

/-- Once a missing value is small enough, the previous three terms cannot have
one term sharing a factor with it followed by two terms coprime to it. -/
private lemma missing_forces_dense {m : ℕ} (hm : 1 < m)
    (miss : ∀ i, 1 ≤ i → a i ≠ m) :
    ∃ N, ∀ i ≥ N, ¬ (Nat.Coprime m (a i) ∧ Nat.Coprime m (a (i+1))) := by
  obtain ⟨N,hN,hbig⟩ := eventually_exceeds (m-1)
  have force (i : ℕ) (hi : N ≤ i) (hg : ¬ Nat.Coprime m (a i))
      (h₁ : Nat.Coprime m (a (i+1))) (h₂ : Nat.Coprime m (a (i+2))) : False := by
    let j := i-2
    obtain ⟨h₀,h₁',h₂'⟩ := terms_front j
    rw [show j+4=i+2 by dsimp [j]; omega] at h₀
    rw [show j+3=i+1 by dsimp [j]; omega] at h₁'
    rw [show j+2=i by dsimp [j]; omega] at h₂'
    have hgt : 1 < Nat.gcd m ((terms j).getD 2 0) := by
      rw [h₂']
      change m.gcd (a i) ≠ 1 at hg
      have hp := Nat.gcd_pos_of_pos_left (a i) (show 0 < m by omega)
      omega
    have hnew : m ∉ terms j := by
      intro hx
      obtain ⟨k,hk,_,he⟩ := mem_terms_iff.mp hx
      exact miss k hk he
    have had : Admissible (terms j) m :=
      ⟨by omega,hnew,hgt,by rw [h₀,h₁']; exact h₂.mul_right h₁⟩
    have hle := next_le had
    rw [← a_at_next] at hle
    have hlo := hbig (j+5) (by dsimp [j]; omega)
    exact miss (j+5) (by omega) (by omega)
  obtain ⟨p,hp,hpm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨n,hn,_,hpN⟩ := prime_divides_late hp N
  have start : ¬ Nat.Coprime m (a n) := by
    have h := gcd_large_of_prime hp (show 0 < m by omega) hpm hpN
    exact fun hc => by rw [hc.gcd_eq_one] at h; omega
  have prop (t : ℕ) : ¬ (Nat.Coprime m (a (n+t)) ∧ Nat.Coprime m (a (n+t+1))) := by
    induction t with
    | zero => simpa using fun h : Nat.Coprime m (a n) ∧ Nat.Coprime m (a (n+1)) => start h.1
    | succ t ih =>
      rintro ⟨u,v⟩
      have hc : Nat.Coprime m (a (n+t+1)) := by simpa [Nat.add_assoc] using u
      have hd : Nat.Coprime m (a (n+t+2)) := by simpa [Nat.add_assoc] using v
      exact force (n+t) (by omega) (fun he => ih ⟨he,hc⟩) hc hd
  refine ⟨n,fun i hi => ?_⟩
  simpa [show n+(i-n)=i by omega] using prop (i-n)


private lemma appears_positive (h₁ : H1) {m : ℕ} (hm : 1 ≤ m) :
    ∃ i, 1 ≤ i ∧ a i = m := by
  by_cases hm1 : m = 1
  · exact ⟨1,by decide,a_one.trans hm1.symm⟩
  by_cases hpp : ∃ p e : ℕ, p.Prime ∧ m = p^e
  · obtain ⟨p,e,hp,rfl⟩ := hpp
    exact appears_prime_power p e hp
  by_contra! hmiss
  have hm' : 1 < m := by omega
  obtain ⟨N,hN⟩ := missing_forces_dense hm' hmiss
  obtain ⟨i,hi,hco⟩ := h₁ m hm' hpp hmiss N
  exact hN i hi hco

private lemma odd_of_even_coprime {a b : ℕ} (ha : Even a) (hc : Nat.Coprime a b) : Odd b := by
  apply Nat.not_even_iff_odd.mp
  intro hb
  have h := Nat.dvd_gcd (even_iff_two_dvd.mp ha) (even_iff_two_dvd.mp hb)
  rw [hc.gcd_eq_one] at h
  omega

private lemma parity_from_even (h₂ : H2) : ∀ n : ℕ, 1 ≤ n →
    Even (a (3*n-1)) ∧ Odd (a (3*n)) ∧ Odd (a (3*n-2)) := by
  intro n hn
  have he := h₂ n hn
  refine ⟨he,?_⟩
  by_cases h : n = 1
  · subst n
    have h₃ : a 3 = 3 := by
      rw [a_from_terms (k := 0) (by decide) (by decide)]
      rfl
    norm_num [h₃,a_one]
  let j := 3*n-4
  obtain ⟨h₀,h₁,h₂⟩ := terms_front j
  rw [show j+4=3*n by dsimp [j]; omega] at h₀
  rw [show j+3=3*n-1 by dsimp [j]; omega] at h₁
  rw [show j+2=3*n-2 by dsimp [j]; omega] at h₂
  have hNear := (terms_valid j).co₀₁.symm
  have hFar := (terms_valid j).co₁₂
  rw [h₀,h₁] at hNear
  rw [h₁,h₂] at hFar
  exact ⟨odd_of_even_coprime he hNear,odd_of_even_coprime he hFar⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247225.main := by
  intro h₁ h₂
  refine ⟨⟨?_,a_injective,?_⟩,parity_from_even h₂⟩
  · intro i hi
    exact a_positive hi
  · intro m hm
    exact appears_positive h₁ hm

end
end OMA.R_oeis_a247225_R1
