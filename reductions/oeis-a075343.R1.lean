import OMAStatements.S_oeis_a075343

namespace OMA.R_oeis_a075343_R1

open OMA.S_oeis_a075343 Finset

/-- A short-interval estimate counting all prime powers, including primes. -/
def H1 : Prop := by
  classical
  exact ∀ x : ℕ, 10^8 ≤ x → Nat.log 2 (x+x.sqrt) <
    ((Ioc x (x+x.sqrt)).filter IsPrimePow).card

/-- Finite certificate on the lengths of the initial composite-count intervals. -/
def H2 : Prop := ∀ n : ℕ, 0<n → n≤15000 → n+1 < a (n+1) - a n

/-- The count first hits n exactly, with a bounded endpoint. -/
lemma endpoint (x n : ℕ) (hn : 0<n) :
    let S := {m : ℕ | x < m ∧ ((Ioo x m).filter (fun k : ℕ => 1<k ∧ ¬ k.Prime)).card=n}
    sInf S ∈ S ∧ x+n+1 ≤ sInf S ∧ sInf S ≤ x+2*n+3 := by
  let C (m : ℕ) := (Ioo x m).filter (fun k : ℕ => 1<k ∧ ¬ k.Prime)
  let b := x+2*n+3
  let f (j : ℕ) := 2*(x/2+2+j)
  have incl : (range n).image f ⊆ C b := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    have jn := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_Ioo.mpr ⟨?_,?_⟩,?_,?_⟩
    · dsimp [f]; omega
    · dsimp [f,b]; omega
    · dsimp [f]; omega
    · exact Nat.not_prime_mul (by decide) (by omega)
  have ub := card_le_card incl
  rw [card_image_of_injective _ (show Function.Injective f by intro i j h; dsimp [f] at h; omega),
    card_range] at ub
  have ex : ∃ m, n ≤ (C m).card := ⟨_,ub⟩
  let m := Nat.find ex
  have lo : n ≤ (C m).card := Nat.find_spec ex
  have mb : m ≤ b := Nat.find_min' ex ub
  have sz := (card_le_card (filter_subset (fun k : ℕ => 1<k ∧ ¬ k.Prime) (Ioo x m))).trans_eq (Nat.card_Ioo _ _)
  change (C m).card ≤ _ at sz
  have xm : x+n+1 ≤ m := by omega
  have prev : ¬ n ≤ (C (m-1)).card := Nat.find_min ex (by change m-1 < m; omega)
  have plus : C m ⊆ insert (m-1) (C (m-1)) := by
    intro z hz
    obtain ⟨h,zp⟩ := mem_filter.mp hz
    obtain ⟨xz,zm⟩ := mem_Ioo.mp h
    by_cases e : z=m-1
    · simp [e]
    · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ioo.mpr ⟨xz,by omega⟩,zp⟩)
  have step := (card_le_card plus).trans (card_insert_le _ _)
  have eq : (C m).card=n := by omega
  let S := {v : ℕ | x<v ∧ (C v).card=n}
  have hm : m ∈ S := ⟨by omega,eq⟩
  have min : sInf S=m := le_antisymm (Nat.sInf_le hm)
    (Nat.find_min' ex (Nat.sInf_mem (show S.Nonempty from ⟨m,hm⟩)).2.ge)
  change sInf S ∈ S ∧ _ ≤ sInf S ∧ sInf S ≤ _
  rw [min]
  exact ⟨hm,xm,mb⟩

lemma advance {n : ℕ} (hn : 0<n) :
    a n+n+1 ≤ a (n+1) ∧ a (n+1) ≤ a n+2*n+3 ∧
    ((Ioo (a n) (a (n+1))).filter (fun k : ℕ => 1<k ∧ ¬k.Prime)).card=n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := endpoint (a (j+1)) (j+1) (by omega)
  exact ⟨h.2.1,h.2.2,h.1.2⟩

lemma growth (j : ℕ) : 1 ≤ a (j+1) ∧ (j+1)*j ≤ 2*a (j+1) ∧
    a (j+1) < (j+2)^2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have h := advance (n:=j+1) (by omega)
    obtain ⟨pos,lo,up⟩ := ih
    exact ⟨by omega,by nlinarith [h.1],by nlinarith [h.2.1]⟩

/-- Two different bases cannot contribute the same exponent e ≥ 2
to a square-root interval. -/
lemma one_base {x b c e : ℕ} (hb : 1<b) (bc : b<c) (he : 2≤e) (left : x<b^e) :
    x+x.sqrt < c^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e≠0)
  have hpow : b^(k+1) ≤ (b^k)^2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have rt := Nat.sqrt_lt'.mpr (left.trans_le hpow)
  have step := Nat.mul_le_mul (Nat.pow_le_pow_left bc.le k) (show b+1≤c from bc)
  rw [pow_succ] at left ⊢
  nlinarith only [step,rt,left]

lemma short_prime {x : ℕ} (h : Nat.log 2 (x+x.sqrt) <
    ((Ioc x (x+x.sqrt)).filter IsPrimePow).card) :
    ∃ p : ℕ, p.Prime ∧ x<p ∧ p≤x+x.sqrt := by
  classical
  let T := (Ioc x (x+x.sqrt)).filter IsPrimePow
  by_contra! none
  have repr (m : ℕ) (hm : m∈T) : ∃ e : ℕ, 2≤e ∧ ∃ p : ℕ, p.Prime ∧ m=p^e := by
    obtain ⟨hi,hpow⟩ := mem_filter.mp hm
    obtain ⟨p,e,hp,he,ep⟩ := (isPrimePow_nat_iff m).mp hpow
    have eq := ep.symm
    obtain ⟨lo,up⟩ := mem_Ioc.mp hi
    refine ⟨e,?_,p,hp,eq⟩
    by_contra! small
    have : e=1 := by omega
    have same : m=p := by simpa [this] using eq
    exact (not_lt_of_ge up) (none m (same ▸ hp) lo)
  let exponent (m : ℕ) := if hm : m∈T then (repr m hm).choose else 0
  have spec {m : ℕ} (hm : m∈T) : 2≤exponent m ∧ ∃ p : ℕ, p.Prime ∧ m=p^(exponent m) := by
    simpa [exponent,hm] using (repr m hm).choose_spec
  have size := card_le_card_of_injOn (s:=T) (t:=Icc 1 (Nat.log 2 (x+x.sqrt))) exponent (by
    intro m hm
    obtain ⟨he,p,hp,eq⟩ := spec hm
    have hi := (mem_Ioc.mp (mem_filter.mp hm).1).2
    exact mem_Icc.mpr ⟨by omega, Nat.le_log_of_pow_le (by decide)
      ((Nat.pow_le_pow_left hp.two_le _).trans (eq ▸ hi))⟩) (by
    intro m hm z hz eq
    obtain ⟨he,p,hp,ep⟩ := spec hm
    obtain ⟨_,q,hq,eq'⟩ := spec hz
    rw [← eq] at eq'
    obtain ⟨lm,um⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    obtain ⟨lz,uz⟩ := mem_Ioc.mp (mem_filter.mp hz).1
    rcases lt_trichotomy p q with pq | pq | pq
    · have := one_base hp.one_lt pq he (ep ▸ lm)
      omega
    · rw [ep,eq',pq]
    · have := one_base hq.one_lt pq he (eq' ▸ lz)
      omega)
  simp only [Nat.card_Icc,Nat.add_one_sub_one] at size
  change Nat.log 2 (x+x.sqrt) < T.card at h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a075343.main := by
  intro powers early n hn
  have h := advance hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  change a (j+1)+(j+1)+1 ≤ a (j+1+1) ∧ _ at h
  obtain ⟨pos,lo,up⟩ := growth j
  by_cases small : j+1≤15000
  · have length := early (j+1) hn small
    by_contra! none
    have all : ∀ p ∈ Ioo (a (j+1)) (a (j+1+1)), 1<p ∧ ¬p.Prime := by
      intro p hp
      obtain ⟨l,r⟩ := mem_Ioo.mp hp
      exact ⟨by omega,fun prime => (not_le_of_gt r) (none p prime l)⟩
    rw [filter_eq_self.mpr all,Nat.card_Ioo] at h
    omega
  · have large : 10^8 ≤ a (j+1) := by
      have lb := Nat.mul_le_mul (show 15001≤j+1 by omega) (show 15000≤j by omega)
      omega
    obtain ⟨p,hp,l,r⟩ := short_prime (powers _ large)
    have rt := Nat.sqrt_lt'.mpr up
    refine ⟨p,hp,l,?_⟩
    change p < a (j+1+1)
    omega

end OMA.R_oeis_a075343_R1
