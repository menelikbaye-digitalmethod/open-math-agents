import OMAStatements.S_oeis_a226770

-- Credit: @RoaringRagnar

open OMA.S_oeis_a226770

namespace DivisorClosure

theorem prime_reach {p : ℕ} (hp : p.Prime) (d : ℕ) (hd : 0 < d) (hlt : d < p) :
    reached p d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases h : d = 1
    · subst d
      exact .refl
    have nd : ¬ d ∣ p := fun hab => by
      rcases hp.eq_one_or_self_of_dvd d hab with hh | hh <;> omega
    have hpos : 0 < p % d := Nat.pos_of_ne_zero fun hh => nd (Nat.dvd_of_mod_eq_zero hh)
    have hmod := Nat.mod_lt p hd
    let r := d - p % d
    have hr : r < d := by dsimp [r]; omega
    have prev := ih r hr (by dsimp [r]; omega) (by omega)
    apply Relation.ReflTransGen.tail prev
    refine ⟨by omega, by omega, p / d + 1, ?_⟩
    have := Nat.div_add_mod p d
    dsimp [r]
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem prime_count (p : ℕ) (hp : p.Prime) : a p = p-2 := by
  classical
  unfold a
  rw [Finset.filter_eq_self.mpr (fun d hd => prime_reach hp d
    (by have := (Finset.mem_Ioo.mp hd).1; omega) (Finset.mem_Ioo.mp hd).2)]
  simp only [Nat.card_Ioo]
  omega

theorem zero_iff (n : ℕ) (hn : 1 ≤ n) : a n = 0 ↔ (n+1).Prime := by
  classical
  constructor
  · intro hz
    by_contra h
    obtain ⟨d,hdvd,hd,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (by omega : 2 ≤ n+1)).mp h
    have hdn : d < n := by
      by_contra! hdn
      have he : d=n := by omega
      subst d
      have h1 : n ∣ 1 := (Nat.dvd_add_iff_right (dvd_refl n)).mpr hdvd
      have := Nat.le_of_dvd (by decide : 0<1) h1
      omega
    have hr : reached n d := Relation.ReflTransGen.single ⟨hd,hlt,hdvd⟩
    have hm : d ∈ (Finset.Ioo 1 n).filter (reached n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hd,hdn⟩,hr⟩
    have hh := Finset.card_pos.mpr ⟨d,hm⟩
    change ((Finset.Ioo 1 n).filter (reached n)).card = 0 at hz
    omega
  · intro hp
    have only_one {d : ℕ} (h : reached n d) : d=1 := by
      induction h with
      | refl => rfl
      | tail _ step ih =>
        obtain ⟨h₁,h₂,h₃⟩ := step
        rw [ih] at h₂ h₃
        rcases hp.eq_one_or_self_of_dvd _ h₃ with h | h <;> omega
    unfold a
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro d hd
    obtain ⟨hg,hr⟩ := Finset.mem_filter.mp hd
    have := (Finset.mem_Ioo.mp hg).1
    have := only_one hr
    omega

theorem divides_reached {n x d : ℕ} (hr : reached n x) (hd : 1 < d) (hdiv : d ∣ x) :
    reached n d := by
  cases hr with
  | refl =>
    have := Nat.le_of_dvd (by decide : 0<1) hdiv
    omega
  | tail prev hs =>
    obtain ⟨h₁,h₂,h₃⟩ := hs
    have := Nat.le_of_dvd (by omega) hdiv
    exact prev.tail ⟨hd,by omega,dvd_trans hdiv h₃⟩

theorem no_common_prime {p n d : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hr : reached n d) : ¬ p ∣ d := by
  induction hr with
  | refl => exact hp.not_dvd_one
  | tail _ hs ih =>
    intro h
    exact ih ((Nat.dvd_add_iff_right hpn).mpr (dvd_trans h hs.2.2))


theorem coprime_residue {n x : ℕ} (h : n.Coprime x) : n.Coprime (x%n) := by
  unfold Nat.Coprime at *
  rwa [Nat.gcd_comm n (x%n), ← Nat.gcd_rec]

/-- A multiplier preserves membership in the reached set of unit residues. -/
def stable (n b : ℕ) := ∀ d < n, n.Coprime d → (reached n (b*d%n) ↔ reached n d)

theorem undo_powers {n b : ℕ} (hc : n.Coprime b)
    (back : ∀ d < n, n.Coprime d → reached n (b*d%n) → reached n d)
    (j d : ℕ) (hd : d<n) (hu : n.Coprime d) : reached n (b^j*d%n) → reached n d := by
  induction j generalizing d with
  | zero => simp [Nat.mod_eq_of_lt hd]
  | succ j ih =>
    intro h
    apply back d hd hu
    apply ih _ (Nat.mod_lt _ (by omega)) (coprime_residue (hc.mul_right hu))
    simpa only [Nat.mul_mod_mod,pow_succ,Nat.mul_assoc] using h

theorem stable_of_back {n b : ℕ} (hn : 1<n) (hc : n.Coprime b)
    (back : ∀ d < n, n.Coprime d → reached n (b*d%n) → reached n d) : stable n b := by
  intro d hd hu
  refine ⟨back d hd hu, ?_⟩
  intro h
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr (by omega : 0<n)).ne'
  apply undo_powers hc back j _ (Nat.mod_lt _ (by omega)) (coprime_residue (hc.mul_right hu))
  change n.totient = j+1 at hj
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← pow_succ, ← hj]
  have hmod := (Nat.ModEq.pow_totient hc.symm).mul_right d
  simpa [show (b^n.totient*d)%n=d from by simpa [Nat.ModEq,Nat.mod_eq_of_lt hd] using hmod] using h

theorem short_multiplier {n q d : ℕ} (hq : 1<q) (hd : 1<d) (hs : q*d<2*n)
    (h : reached n (q*d%n)) : reached n d := by
  by_cases low : q*d<n
  · rw [Nat.mod_eq_of_lt low] at h
    exact divides_reached h hd (dvd_mul_left d q)
  · have eq : q*d%n=q*d-n := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    have he : n+q*d%n=q*d := by omega
    exact h.tail ⟨hd,by rw [he]; nlinarith,by rw [he]; exact dvd_mul_left d q⟩

/-- Multiplication by each positive q below p preserves reachability on unit residues.
If qd is at least 2n, multiplying d by floor(n/d)+1 gives a smaller residue.
The two inductions let us transfer reachability across this smaller multiplier. -/
theorem small_stable {p k : ℕ} (hp : p.Prime) (hk : 0<k) (q : ℕ) (hq : 0<q) (hqp : q<p) :
    stable (p^k) q := by
  let n := p^k
  have hn : 1<n := one_lt_pow₀ hp.one_lt (by omega)
  have unit {b : ℕ} (hb : 0<b) (hlt : b<p) : n.Coprime b :=
    (Nat.coprime_pow_left_iff hk p b).mpr (hp.coprime_iff_not_dvd.mpr
      (fun dv => (not_le_of_gt hlt) (Nat.le_of_dvd hb dv)))
  change stable n q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    by_cases h1 : q=1
    · subst q; intro d hd _; simp [Nat.mod_eq_of_lt hd]
    apply stable_of_back hn (unit hq hqp)
    intro d hd hu
    induction d using Nat.strong_induction_on with
    | h d inner =>
      intro hr
      by_cases small : d≤1
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp small with rfl | rfl
        · simpa using hr
        · exact .refl
      by_cases hs : q*d<2*n
      · exact short_multiplier (by omega) (by omega) hs hr
      let b := n/d+1
      have decomp := Nat.div_add_mod n d
      have rem_lt := Nat.mod_lt n (by omega : 0<d)
      have rem_pos : 0<n%d := by
        by_contra! h
        have hh := hu.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero (by omega : n%d=0))
        omega
      have bmul : b*d = n+(d-n%d) := by
        dsimp [b]; rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (n/d) d]; omega
      have bsmall : b<q := by
        by_contra! hh
        have := Nat.mul_le_mul_right d hh
        omega
      have hb : 0<b := Nat.succ_pos _
      have bst := ih b bsmall hb (by omega)
      let z := b*d%n
      have hz : z = d-n%d := by
        dsimp [z]; rw [bmul,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
      have zu : n.Coprime z := coprime_residue ((unit hb (by omega)).mul_right hu)
      apply (bst d hd hu).mp
      apply inner z (by omega) (by omega) zu
      have qdu := coprime_residue ((unit hq hqp).mul_right hu)
      have hr' := (bst (q*d%n) (Nat.mod_lt _ (by omega)) qdu).mpr hr
      simpa only [z,Nat.mul_mod_mod,mul_left_comm] using hr'


theorem stable_pow {n b : ℕ} (hc : n.Coprime b) (hb : stable n b) (j : ℕ) :
    stable n (b^j) := by
  induction j with
  | zero => intro d hd _; simp [Nat.mod_eq_of_lt hd]
  | succ j ih =>
    intro d hd hu
    rw [pow_succ,Nat.mul_assoc,← Nat.mul_mod_mod]
    exact (ih _ (Nat.mod_lt _ (by omega)) (coprime_residue (hc.mul_right hu))).trans (hb d hd hu)

/-- A power of p-1 is -1 modulo each odd prime power, so reflection preserves reachability. -/
theorem reflect_reached {p k d : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0<k)
    (hd : d < p^k) (hu : (p^k).Coprime d) (hr : reached (p^k) d) : reached (p^k) (p^k-d) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let n := p^(j+1)
  let b := p-1
  have hp2 := hp.two_le
  have hc : n.Coprime b := (Nat.coprime_pow_left_iff (by omega : 0<j+1) p b).mpr
    (hp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (show 0<b by dsimp [b]; omega) h
      dsimp [b] at this; omega))
  have hs := small_stable hp (by omega : 0<j+1) b (by dsimp [b]; omega) (by dsimp [b]; omega)
  have hrr := (stable_pow hc hs (p^j) d hd hu).mpr hr
  have diff : (p : ℤ) ∣ (b : ℤ) - (-1) := by
    dsimp [b]; rw [Nat.cast_sub (by omega : 1≤p)]; simp
  have pw := dvd_sub_pow_of_dvd_sub diff j
  rw [(ho.pow (n:=j)).neg_one_pow] at pw
  have natdv : n ∣ b^(p^j)+1 := by exact_mod_cast (by simpa using pw :
    (p : ℤ)^(j+1) ∣ (b : ℤ)^(p^j)+1)
  have hn : 1<n := one_lt_pow₀ hp.one_lt (by omega)
  have hpos : 0<d := by
    by_contra! h; have he : d=0 := by omega
    change n.Coprime d at hu
    simp [he] at hu; omega
  change d<n at hd
  have dv : n ∣ b^(p^j)*d+d := by simpa [add_mul] using dvd_mul_of_dvd_left natdv d
  have eq : b^(p^j)*d ≡ n-d [MOD n] := by
    apply Nat.ModEq.add_right_cancel' d
    rw [Nat.sub_add_cancel hd.le]
    simpa [Nat.ModEq] using Nat.modEq_zero_iff_dvd.mpr dv
  have em := Nat.mod_eq_of_modEq eq (by omega : n-d<n)
  simpa only [em] using hrr

/-- With r = n mod d, either d-r is a smaller unit or r is. In the latter case
the reflected double n-2r provides a predecessor, since d divides 2(n-r). -/
theorem all_units {p k : ℕ} (hp : p.Prime) (ho : Odd p) (hk : 0<k) (d : ℕ)
    (hd : d < p^k) (hu : (p^k).Coprime d) : reached (p^k) d := by
  let n := p^k
  change n.Coprime d at hu
  change d<n at hd
  change reached n d
  have hn : 1<n := one_lt_pow₀ hp.one_lt hk.ne'
  have unit (x : ℕ) : n.Coprime x ↔ ¬ p ∣ x :=
    (Nat.coprime_pow_left_iff hk p x).trans hp.coprime_iff_not_dvd
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have pd := (unit d).mp hu
    have dpos : 0<d := Nat.pos_of_ne_zero (fun e => pd (by rw [e]; exact dvd_zero _))
    by_cases one : d=1
    · subst d; exact .refl
    let r := n%d
    have rl : r<d := Nat.mod_lt _ dpos
    have rp : 0<r := by
      by_contra! hh
      have := hu.symm.eq_one_of_dvd (Nat.dvd_of_mod_eq_zero (show n%d=0 by omega))
      omega
    have dec := Nat.div_add_mod n d
    change d*(n/d)+r=n at dec
    by_cases ok : ¬ p ∣ d-r
    · have prev := ih (d-r) (by omega) ((unit _).mpr ok) (by omega)
      exact prev.tail ⟨by omega,by omega,n/d+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩
    · have bad : p ∣ d-r := Classical.not_not.mp ok
      have ur : n.Coprime r := (unit _).mpr (fun h => pd (by
        simpa [Nat.sub_add_cancel rl.le] using dvd_add bad h))
      have prev := ih r rl ur (by omega)
      have h2p : 2<p := by have := hp.two_le; obtain ⟨t,ht⟩ := ho; omega
      have ur2 : n.Coprime (2*r) :=
        ((unit _).mpr (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)).mul_right ur
      have bound : 2*r<n := by
        have qpos : 1≤n/d := (Nat.le_div_iff_mul_le dpos).mpr (by omega)
        have := Nat.mul_le_mul_left d qpos
        omega
      have hr2 := (small_stable hp hk 2 (by decide) h2p r (by omega : r<n) ur).mpr prev
      change reached n (2*r%n) at hr2
      rw [Nat.mod_eq_of_lt bound] at hr2
      have ref := reflect_reached hp ho hk bound ur2 hr2
      exact ref.tail ⟨by omega,by omega,2*(n/d),by
        rw [show d*(2*(n/d))=2*(d*(n/d)) by ring]; omega⟩

theorem full_count (p k : ℕ) (hp : p.Prime) (ho : Odd p) (hk : 0<k) :
    a (p^k) = p^k - p^(k-1) - 1 := by
  classical
  let n := p^k
  have hn : 1<n := one_lt_pow₀ hp.one_lt hk.ne'
  let s := (Finset.Ioo 1 n).filter (reached n)
  have h1 : 1 ∉ s := by simp [s]
  have eq : insert 1 s = (Finset.range n).filter (n.Coprime ·) := by
    ext d
    constructor
    · intro hd
      rcases Finset.mem_insert.mp hd with rfl | h
      · simpa using hn
      obtain ⟨hd,hr⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ioo.mp hd).2,
        (Nat.coprime_pow_left_iff hk p d).mpr (hp.coprime_iff_not_dvd.mpr
          (no_common_prime hp (dvd_pow_self _ hk.ne') hr))⟩
    · intro hd
      obtain ⟨hd,hu⟩ := Finset.mem_filter.mp hd
      have lt := Finset.mem_range.mp hd
      by_cases h : d=1
      · simp [h]
      · have ne : d ≠ 0 := by intro h; simp [h] at hu; omega
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega,lt⟩,all_units hp ho hk d lt hu⟩)
  have hcard := congrArg Finset.card eq
  rw [Finset.card_insert_of_notMem h1, ← Nat.totient_eq_card_coprime] at hcard
  change s.card+1=Nat.totient (p^k) at hcard
  rw [Nat.totient_prime_pow hp hk,Nat.mul_sub,Nat.mul_one] at hcard
  have he : p^(k-1)*p=p^k := by rw [← pow_succ,show k-1+1=k by omega]
  rw [he] at hcard
  change s.card = _
  omega

end DivisorClosure

theorem OMA.solution : type_of% @OMA.S_oeis_a226770.main :=
  ⟨DivisorClosure.zero_iff, DivisorClosure.prime_count, DivisorClosure.full_count⟩
