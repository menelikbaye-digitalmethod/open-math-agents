import OMAStatements.S_oeis_a367646

/-!
# Decimal opportunities for the generalized comma sequence

The smallest unseen backward proposal wins; the standard comma step is added
only if every backward proposal has already been visited. This implies escape
from every bounded interval, and no run of 99 consecutive values can be missed.
At a large upward jump, the reflection of the new term about the previous one
had already occurred.

For a cut with left suffix x and right prefix p of length v, the proposed
new value is b − (x·10^v+p). Its decade is determined by the quotient
of b−p, and its final digit is (b−p) mod 10. We prove that every opportunity
for a decade after its escape threshold must have an already observed digit.
H1 tests only decades skipped in a single actual ascent. H2 concerns a
partly observed decade and permits any missing digit. Both tests are also
necessary if the sequence is surjective.

Source: Scott R. Shannon, OEIS A367646, https://oeis.org/A367646.
-/

open OMA.S_oeis_a367646
namespace OMA.A367646

private abbrev Seen (a : ℕ → ℕ) (n : ℕ) : Set ℕ := {v | ∃ j < n, a j = v}

private abbrev Follows (a : ℕ → ℕ) : Prop := a 0 = 0 ∧ a 1 = 1 ∧
  ∀ i : ℕ, a (i+2) = nextTerm (a i) (a (i+1)) (Seen a (i+2))

theorem digit_bounds {b : ℕ} (hb : 0 < b) :
    0 < (decimal b).headD 0 ∧ (decimal b).headD 0 < 10 := by
  have hnil : Nat.digits 10 b ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne'
  have hd : (decimal b).headD 0 = (Nat.digits 10 b).getLast hnil := by
    simp [decimal, Nat.ne_of_gt hb, List.getLast?_eq_some_getLast hnil]
  rw [hd]
  exact ⟨Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hb.ne'),
    Nat.digits_lt_base (by decide) (List.getLast_mem hnil)⟩

private theorem step_cases (a b : ℕ) (seen : Set ℕ) (hb : 0 < b) :
    (nextTerm a b seen ∉ seen ∧ nextTerm a b seen ≤ b) ∨
    (b < nextTerm a b seen ∧ nextTerm a b seen ≤ b+99) := by
  classical
  by_cases h : {k : ℕ | CommaStep a b k ∧ k ≤ b ∧ b-k ∉ seen}.Nonempty
  · simp only [nextTerm, if_pos h]
    have fin : {k : ℕ | CommaStep a b k ∧ k ≤ b ∧ b-k ∉ seen}.Finite :=
      (Set.finite_le_nat b).subset fun _ hk => hk.2.1
    have hm := h.csSup_mem fin
    exact Or.inl ⟨hm.2.2, Nat.sub_le ..⟩
  · simp only [nextTerm, if_neg h]
    have bounds := digit_bounds hb
    exact Or.inr ⟨by omega, by omega⟩

theorem positive {a : ℕ → ℕ} (hs : Follows a) (i : ℕ) : 0 < a (i+1) := by
  induction i with
  | zero => simp [hs.2.1]
  | succ i ih =>
    rw [show i.succ+1=i+2 by omega, hs.2.2 i]
    rcases step_cases (a i) (a (i+1)) (Seen a (i+2)) ih with h | h
    · by_contra! hz
      exact h.1 ⟨0,by omega, hs.1.trans (by omega)⟩
    · omega

private theorem progress {a : ℕ → ℕ} (h : Follows a) (i : ℕ) :
    (a (i+2) ∉ Seen a (i+2) ∧ a (i+2) ≤ a (i+1)) ∨
      (a (i+1) < a (i+2) ∧ a (i+2) ≤ a (i+1)+99) := by
  simpa only [h.2.2 i] using step_cases (a i) (a (i+1)) (Seen a (i+2)) (positive h i)

/-- Every bounded interval is eventually left for good. An arrival from above
can occur only at a previously unused value. All other arrivals come from below. -/
theorem escape {a : ℕ → ℕ} (h : Follows a) (B : ℕ) :
    ∃ T, ∀ i ≥ T, B < a i := by
  induction B with
  | zero =>
    refine ⟨1, fun i hi => ?_⟩
    exact (show i-1+1=i by omega) ▸ positive h (i-1)
  | succ B ih =>
    obtain ⟨T,hT⟩ := ih
    by_cases hv : ∃ r ≥ T, a r = B+1
    · obtain ⟨r,hr,he⟩ := hv
      refine ⟨r+2,fun j hj => ?_⟩
      let i := j-2
      have hi : i+2=j := by dsimp [i]; omega
      have hprev := hT (i+1) (by omega)
      have hj' := hT j (by omega)
      rcases progress h i with hc|hc
      · rw [hi] at hc
        by_contra! hbad
        exact hc.1 ⟨r,by omega,by omega⟩
      · rw [hi] at hc
        omega
    · refine ⟨T,fun j hj => ?_⟩
      have hgt := hT j hj
      by_contra! hbad
      exact hv ⟨j,hj,by omega⟩

/-- Ascent adds at most 99, independently of the lengths of the two terms. -/
theorem ascent_bound {a : ℕ → ℕ} (h : Follows a) (i : ℕ) : a (i+1) ≤ a i + 99 := by
  cases i with
  | zero => simp [h.1, h.2.1]
  | succ i =>
    change a (i+2) ≤ a (i+1)+99
    rcases progress h i with hc|hc <;> omega

/-- Each block of 99 consecutive nonnegative integers contains a term. -/
theorem block_hit {a : ℕ → ℕ} (h : Follows a) (m : ℕ) :
    ∃ i, m ≤ a i ∧ a i ≤ m+98 := by
  classical
  by_cases hm : m=0
  · subst m; exact ⟨0,by simp [h.1],by simp [h.1]⟩
  obtain ⟨T,hT⟩ := escape h m
  have hex : ∃ i, m ≤ a i := ⟨T,(hT T le_rfl).le⟩
  let j := Nat.find hex
  have hj : m ≤ a j := Nat.find_spec hex
  have hj0 : 0 < j := by
    by_contra! hn
    rw [show j=0 by omega, h.1] at hj
    omega
  have hp : a (j-1) < m := by
    by_contra! hh
    have hmin := Nat.find_min' hex hh
    change j ≤ j-1 at hmin
    omega
  have hu := ascent_bound h (j-1)
  rw [show j-1+1=j by omega] at hu
  exact ⟨j,hj,by omega⟩

/-- At most nine consecutive decimal decades can be absent from the range. -/
theorem ten_decades {a : ℕ → ℕ} (h : Follows a) (D : ℕ) :
    ∃ j < 10, ∃ d < 10, ∃ i : ℕ, a i = 10*(D+j)+d := by
  obtain ⟨i,hl,hu⟩ := block_hit h (10*D)
  exact ⟨a i/10-D, by omega, a i%10, Nat.mod_lt _ (by decide), i, by omega⟩

/-- An unseen legal comma difference bounds the next term from above: the
rule subtracts the largest eligible cut. -/
theorem offer_bound {a b k : ℕ} {seen : Set ℕ}
    (hc : CommaStep a b k) (hk : k ≤ b) (hu : b-k ∉ seen) :
    nextTerm a b seen ≤ b-k := by
  classical
  let E : Set ℕ := {v | CommaStep a b v ∧ v ≤ b ∧ b-v ∉ seen}
  have hm : k ∈ E := ⟨hc,hk,hu⟩
  have he : E.Nonempty := ⟨k,hm⟩
  have hb : BddAbove E := ⟨b,fun _ h => h.2.1⟩
  change (if E.Nonempty then b-sSup E else _) ≤ b-k
  rw [if_pos he]
  exact Nat.sub_le_sub_left (le_csSup hb hm) b

/-- A forward move certifies that every backward proposal was visited earlier. -/
theorem ascent_captures {a : ℕ → ℕ} (h : Follows a) (i k : ℕ)
    (hc : CommaStep (a i) (a (i+1)) k) (hk : k ≤ a (i+1))
    (hf : a (i+1) < a (i+2)) : a (i+1)-k ∈ Seen a (i+2) := by
  by_contra hu
  have hu' := offer_bound hc hk hu
  rw [← h.2.2 i] at hu'
  omega

/-- A permanent omission is eventually never even offered. Otherwise the next
term would undershoot the omitted value, contradicting escape to infinity. -/
theorem permanent_omission {a : ℕ → ℕ} (h : Follows a) (m : ℕ)
    (hm : m ∉ Set.range a) :
    ∃ T, ∀ i ≥ T, m ≤ a (i+1) →
      ¬ CommaStep (a i) (a (i+1)) (a (i+1)-m) := by
  obtain ⟨T,hT⟩ := escape h m
  refine ⟨T,fun i hi hb hc => ?_⟩
  have hdiff : a (i+1)-(a (i+1)-m) = m := by omega
  have hu : a (i+1)-(a (i+1)-m) ∉ Seen a (i+2) := by
    rw [hdiff]
    exact fun ⟨j,_,hj⟩ => hm ⟨j,hj⟩
  have z := offer_bound hc (Nat.sub_le ..) hu
  rw [← h.2.2 i, hdiff] at z
  exact (Nat.not_le_of_lt (hT (i+2) (by omega))) z

private theorem cut_value {a b i j : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hj : j ≤ (decimal b).length) :
    Nat.ofDigits 10 (((decimal a).drop i ++ (decimal b).take j).reverse) =
      (a % 10^((decimal a).length-i))*10^j+b/10^((decimal b).length-j) := by
  simp only [decimal, if_neg ha, if_neg hb, List.length_reverse] at hj ⊢
  rw [List.reverse_append, Nat.ofDigits_append]
  simp only [List.reverse_take, List.reverse_drop, List.reverse_reverse, List.length_reverse,
    List.length_drop]
  rw [show (Nat.digits 10 b).length-((Nat.digits 10 b).length-j)=j by omega]
  rw [← Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide),
      ← Nat.self_mod_pow_eq_ofDigits_take _ _ (by decide)]
  ac_rfl

/-- Decimal arithmetic description of the two-sided cuts in a large transition. -/
theorem comma_iff_cut {a b k : ℕ} (ha : 0 < a) (hb : 0 < b) :
    CommaStep a b k ↔ ∃ u v : ℕ, 0 < u ∧ u ≤ (decimal a).length ∧
      0 < v ∧ v ≤ (decimal b).length ∧
      k = (a % 10^u)*10^v+b/10^((decimal b).length-v) := by
  constructor
  · rintro ⟨i,j,hi,hj,hjb,hk⟩
    exact ⟨_,j, Nat.sub_pos_of_lt hi, Nat.sub_le .., hj,hjb,
      hk.trans (cut_value ha.ne' hb.ne' hjb)⟩
  · rintro ⟨u,v,hu,hua,hv,hvb,hk⟩
    refine ⟨(decimal a).length-u,v,by omega,hv,hvb,?_⟩
    rw [cut_value ha.ne' hb.ne' hvb,show (decimal a).length-((decimal a).length-u)=u by omega]
    exact hk

/-- A rising arrival is observed directly. At every other observation the test
uses ordinary division on the two adjacent terms and ignores the greedy choice.
The left suffix controls the decade and the right prefix controls the last digit. -/
private abbrev Witness (a : ℕ → ℕ) (i D d : ℕ) : Prop :=
  (a (i+1) < a (i+2) ∧ a (i+2) = 10*D+d) ∨
    ∃ u v : ℕ, 0 < u ∧ u ≤ (decimal (a i)).length ∧
      0 < v ∧ v ≤ (decimal (a (i+1))).length ∧
      let b := a (i+1)
      let p := b / 10^((decimal b).length-v)
      (b-p)/10 = D + (a i % 10^u)*10^(v-1) ∧ (b-p)%10 = d

/-- Forgetting the last digit removes the residue test completely. -/
private abbrev DecadeWitness (a : ℕ → ℕ) (i D : ℕ) : Prop :=
  (a (i+1) < a (i+2) ∧ a (i+2)/10 = D) ∨
    ∃ u v : ℕ, 0 < u ∧ u ≤ (decimal (a i)).length ∧
      0 < v ∧ v ≤ (decimal (a (i+1))).length ∧
      let b := a (i+1)
      let p := b / 10^((decimal b).length-v)
      (b-p)/10 = D + (a i % 10^u)*10^(v-1)

theorem decade_iff (a : ℕ → ℕ) (i D : ℕ) :
    DecadeWitness a i D ↔ ∃ d < 10, Witness a i D d := by
  constructor
  · rintro (⟨hi,hq⟩ | ⟨u,v,hu,hua,hv,hvb,hq⟩)
    · exact ⟨a (i+2)%10, Nat.mod_lt _ (by decide), Or.inl ⟨hi, by omega⟩⟩
    · let b := a (i+1)
      let p := b / 10^((decimal b).length-v)
      exact ⟨(b-p)%10, Nat.mod_lt _ (by decide), Or.inr ⟨u,v,hu,hua,hv,hvb,hq,rfl⟩⟩
  · rintro ⟨d,hd, ⟨hi,he⟩ | ⟨u,v,hu,hua,hv,hvb,hq,_⟩⟩
    · exact Or.inl ⟨hi,by omega⟩
    · exact Or.inr ⟨u,v,hu,hua,hv,hvb,hq⟩

private theorem coordinates {b p x v D d : ℕ} (hp : p ≤ b) (hv : 0< v) (hd : d<10) :
    b = 10*D+d+(x*10^v+p) ↔
      (b-p)/10 = D+x*10^(v-1) ∧ (b-p)%10 = d := by
  have hpow : x*10^v = 10*(x*10^(v-1)) := by
    conv_lhs => rw [show v = (v-1)+1 by omega, pow_succ]
    ac_rfl
  rw [hpow]
  omega

private theorem witness_iff {a : ℕ → ℕ} (h : Follows a) {i D d : ℕ}
    (hi : 0< i) (hd : d<10) :
    Witness a i D d ↔ (a (i+1) < a (i+2) ∧ a (i+2) = 10*D+d) ∨
      (10*D+d ≤ a (i+1) ∧ CommaStep (a i) (a (i+1)) (a (i+1)-(10*D+d))) := by
  have ha : 0 < a i := (show i-1+1=i by omega) ▸ positive h (i-1)
  have hb := positive h i
  apply or_congr_right
  constructor
  · rintro ⟨u,v,hu,hua,hv,hvb,hq,hr⟩
    have hc : a (i+1) = 10*D+d + ((a i % 10^u)*10^v +
        a (i+1)/10^((decimal (a (i+1))).length-v)) :=
      (coordinates (Nat.div_le_self _ _) hv hd).mpr ⟨hq,hr⟩
    refine ⟨le_trans (Nat.le_add_right _ _) (le_of_eq hc.symm),
      (comma_iff_cut ha hb).mpr ⟨u,v,hu,hua,hv,hvb,?_⟩⟩
    conv_lhs => lhs; rw [hc]
    exact Nat.add_sub_cancel_left ..
  · rintro ⟨hl,hc⟩
    obtain ⟨u,v,hu,hua,hv,hvb,he⟩ := (comma_iff_cut ha hb).mp hc
    refine ⟨u,v,hu,hua,hv,hvb,(coordinates (Nat.div_le_self _ _) hv hd).mp ?_⟩
    omega

/-- Once all future terms exceed a decade, its observed digits stabilize.
No subsequent arithmetic opportunity can have a units digit outside that mask. -/
theorem stabilization {a : ℕ → ℕ} (h : Follows a) (D : ℕ) :
    ∃ T ≥ 3, ∀ (i d : ℕ), T ≤ i+2 → d < 10 → Witness a i D d → 10*D+d ∈ Seen a T := by
  obtain ⟨N,hN⟩ := escape h (10*D+9)
  let T := max N 3
  refine ⟨T,by simp [T],?_⟩
  intro i d hi hd hw
  have hT : ∀ j ≥ T, 10*D+9 < a j := fun j hj => hN j (le_trans (le_max_left ..) hj)
  have hz := hT (i+2) hi
  have hii : 0< i := by dsimp [T] at hi; omega
  rcases (witness_iff h hii hd).mp hw with ⟨_,he⟩ | ⟨hb,hc⟩
  · omega
  · by_contra hm
    have hdiff : a (i+1)-(a (i+1)-(10*D+d)) = 10*D+d := by omega
    have hu : a (i+1)-(a (i+1)-(10*D+d)) ∉ Seen a (i+2) := by
      rw [hdiff]
      rintro ⟨j,_,hj⟩
      by_cases hjs : j< T
      · exact hm ⟨j,hjs,hj⟩
      · have hj' := hT j (by omega)
        omega
    have z := offer_bound hc (Nat.sub_le ..) hu
    rw [← h.2.2 i,hdiff] at z
    omega

/-- Every actual arrival after the two initial conditions is a valid witness.
Thus the decimal opportunity conditions impose no extra distribution hypothesis. -/
theorem arrival {a : ℕ → ℕ} (h : Follows a) {i D d : ℕ} (hi : 0< i)
    (hd : d<10) (he : a (i+2)=10*D+d) : Witness a i D d := by
  classical
  apply (witness_iff h hi hd).mpr
  let b := a (i+1)
  let E : Set ℕ := {k | CommaStep (a i) b k ∧ k ≤ b ∧ b-k ∉ Seen a (i+2)}
  by_cases hn : E.Nonempty
  · have fin : E.Finite := (Set.finite_le_nat b).subset fun _ hk => hk.2.1
    have hm := hn.csSup_mem fin
    have hval : 10*D+d = b-sSup E := by
      rw [← he,h.2.2 i]
      change (if E.Nonempty then _ else _) = _
      rw [if_pos hn]
    obtain ⟨hc,hb,_⟩ := hm
    refine Or.inr ⟨by dsimp [b] at *; omega,?_⟩
    change CommaStep (a i) b (b-(10*D+d))
    rw [show b-(10*D+d)=sSup E by omega]
    exact hc
  · have hval : a (i+2) = b+(10*(a i%10)+(decimal b).headD 0) := by
      rw [h.2.2 i]
      change (if E.Nonempty then _ else _) = _
      rw [if_neg hn]
    have hpositive := positive h i
    have hdigit : 0 < (decimal b).headD 0 := (digit_bounds hpositive).1
    refine Or.inl ⟨?_,he⟩
    change b < _
    omega

private theorem standard_cut {a b : ℕ} (ha : 0< a) (hb : 0< b) :
    CommaStep a b (10*(a%10)+(decimal b).headD 0) := by
  have hna : (Nat.digits 10 a) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr ha.ne'
  have hnb : (Nat.digits 10 b) ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hb.ne'
  have fla : 0 < (decimal a).length := by simpa [decimal, ha.ne'] using List.length_pos_iff.mpr hna
  have flb : 0 < (decimal b).length := by simpa [decimal, hb.ne'] using List.length_pos_iff.mpr hnb
  have head : (decimal b).headD 0 = b/10^((decimal b).length-1) := by
    simp [decimal,hb.ne',List.getLast?_eq_some_getLast hnb,
      Nat.self_div_pow_eq_ofDigits_drop _ _ (by decide : 2≤10),List.drop_length_sub_one hnb]
  apply (comma_iff_cut ha hb).mpr
  refine ⟨1,1,by decide,fla,by decide,flb,?_⟩
  rw [head, pow_one, Nat.mul_comm 10]

/-- Large forward moves extend a three-term arithmetic progression of observed
values: the reflection of the new term about its predecessor was already seen. -/
theorem reflected_ascent {a : ℕ → ℕ} (h : Follows a) {i : ℕ} (hi : 0< i)
    (hb : 99≤a (i+1)) (up : a (i+1)< a (i+2)) :
    2*a (i+1)-a (i+2) ∈ Seen a (i+2) := by
  classical
  let b := a (i+1)
  let d := 10*(a i%10)+(decimal b).headD 0
  have hbudget : d≤b := by have hg := digit_bounds (positive h i); dsimp [d,b]; omega
  have ha : 0 < a i := (show i-1+1=i by omega) ▸ positive h (i-1)
  have hc : CommaStep (a i) b d := standard_cut ha (positive h i)
  have hr := ascent_captures h i d hc hbudget up
  let E : Set ℕ := {k | CommaStep (a i) b k ∧ k ≤ b ∧ b-k ∉ Seen a (i+2)}
  have he : ¬E.Nonempty := by
    rintro ⟨k,hk⟩
    exact hk.2.2 (ascent_captures h i k hk.1 hk.2.1 up)
  have hu : a (i+2)=b+d := by
    rw [h.2.2 i]
    change (if E.Nonempty then _ else _) = _
    rw [if_neg he]
  have hz : 2*a (i+1)-a (i+2) = a (i+1)-d := by dsimp [b] at *; omega
  rwa [hz]

/-- The first upcrossing of a positive threshold is a single bounded jump.
At large heights its reflection about the lower endpoint is an earlier term. -/
theorem first_crossing {a : ℕ → ℕ} (h : Follows a) (m : ℕ) (hm : 0< m) :
    ∃ j : ℕ, a j < m ∧ m ≤ a (j+1) ∧ a (j+1) ≤ a j+99 ∧
      (99 ≤ a j → 2*a j-a (j+1) ∈ Seen a (j+1)) := by
  classical
  obtain ⟨k,hk,_⟩ := block_hit h m
  have hex : ∃ i, m≤a i := ⟨k,hk⟩
  let x := Nat.find hex
  have hx : m≤a x := Nat.find_spec hex
  have hxpos : 0< x := by
    by_contra! hh
    rw [show x=0 by omega,h.1] at hx
    omega
  let j := x-1
  have hj : j+1=x := by dsimp [j]; omega
  have hlow : a j< m := by
    by_contra! hb
    have hmin : x≤j := Nat.find_min' hex hb
    omega
  have hupper : m≤a (j+1) := hj.symm ▸ hx
  refine ⟨j,hlow,hupper,ascent_bound h j,?_⟩
  intro hbig
  have hj2 : 2≤j := by
    by_contra! hjl
    rcases (show j=0 ∨ j=1 by omega) with hj0|hj1
    · rw [hj0,h.1] at hbig; omega
    · rw [hj1,h.2.1] at hbig; omega
  have hidx : j-1+1=j := by omega
  have hidx' : j-1+2=j+1 := by omega
  have hr := reflected_ascent h (i:=j-1) (by omega)
    (by simpa only [hidx] using hbig)
    (by simpa only [hidx,hidx'] using hlow.trans_le hupper)
  simpa only [hidx,hidx'] using hr

end OMA.A367646

open OMA.A367646

namespace OMA.R_oeis_a367646_R1

/-- Access to a previously untouched decade. Only its quotient matters. The
right-prefix remainder may produce any of its ten digits. -/
def H1 : Prop := ∀ a : ℕ → ℕ, (a 0=0 ∧ a 1=1 ∧ ∀ i : ℕ, a (i+2) =
    nextTerm (a i) (a (i+1)) {v | ∃ j < i+2, a j = v}) → ∀ D N : ℕ, 3 ≤ N → 0 < D →
  (∃ j : ℕ, j+1< N ∧ a j<10*D ∧ 10*D+10 ≤ a (j+1) ∧ a (j+1) ≤ a j+99 ∧
    (99 ≤ a j → ∃ t< j+1, a t = 2*a j-a (j+1))) →
  (∀ d < 10, (¬ ∃ t< N, a t=10*D+d)) →
    ∃ i : ℕ, N ≤ i+2 ∧ ((a (i+1) < a (i+2) ∧ a (i+2)/10 = D) ∨
      ∃ u v : ℕ, 0 < u ∧ u ≤ (decimal (a i)).length ∧
        0 < v ∧ v ≤ (decimal (a (i+1))).length ∧
        let b := a (i+1)
        let p := b / 10^((decimal b).length-v)
        (b-p)/10 = D+(a i % 10^u)*10^(v-1))

/-- Completion of a partly observed decade. A witness for any formerly missing
units digit suffices, including a raw comma cut the greedy rule might reject. -/
def H2 : Prop := ∀ a : ℕ → ℕ, (a 0=0 ∧ a 1=1 ∧ ∀ i : ℕ, a (i+2) =
    nextTerm (a i) (a (i+1)) {v | ∃ j < i+2, a j = v}) → ∀ D N : ℕ, 3 ≤ N →
  (∃ d < 10, (∃ t< N, a t=10*D+d)) → (∃ d < 10, (¬ ∃ t< N, a t=10*D+d)) →
    ∃ i d : ℕ, N ≤ i+2 ∧ d<10 ∧ (¬ ∃ t< N, a t=10*D+d) ∧
    ((a (i+1) < a (i+2) ∧ a (i+2) = 10*D+d) ∨
      ∃ u v : ℕ, 0 < u ∧ u ≤ (decimal (a i)).length ∧
        0 < v ∧ v ≤ (decimal (a (i+1))).length ∧
        let b := a (i+1)
        let p := b / 10^((decimal b).length-v)
        (b-p)/10 = D+(a i % 10^u)*10^(v-1) ∧ (b-p)%10 = d)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367646.main := by
  intro entry complete a h0 h1 hrec m
  have ha : Follows a := ⟨h0,h1,hrec⟩
  let D := m/10
  let d := m%10
  have hd : d<10 := Nat.mod_lt _ (by decide)
  have hm : 10*D+d=m := by dsimp [D,d]; omega
  obtain ⟨T,hT,stable⟩ := stabilization ha D
  obtain ⟨j,hleft,hright,hjump,hreflect⟩ := first_crossing ha (max 1 (10*D)) (by omega)
  let N := max T (j+2)
  have ht : T≤N := le_max_left ..
  have hjN : j+1< N := by dsimp [N]; omega
  have incl {x : ℕ} : x ∈ Seen a T → x ∈ Seen a N := by
    rintro ⟨j,hj,he⟩
    exact ⟨j,by omega,he⟩
  by_contra hab
  have absent : 10*D+d ∉ Seen a N := fun ⟨j,_,hj⟩ => hab ⟨j,hj.trans hm⟩
  by_cases touched : ∃ r < 10, 10*D+r ∈ Seen a N
  · obtain ⟨i,r,hi,hr,miss,hw⟩ := complete a ha D N (by omega) touched ⟨d,hd,absent⟩
    exact miss (incl (stable i r (by omega) hr hw))
  · have empty : ∀ r < 10, 10*D+r ∉ Seen a N := fun r hr hin => touched ⟨r,hr,hin⟩
    have Dpos : 0< D := by
      by_contra! he
      have zz := empty 0 (by decide)
      have eq : 10*D+0=0 := by omega
      exact zz ⟨0,by omega,h0.trans eq.symm⟩
    have hrout : 10*D+10 ≤ a (j+1) := by
      by_contra! he
      have hz := empty (a (j+1)-10*D) (by omega)
      exact hz ⟨j+1,hjN,by omega⟩
    obtain ⟨i,hi,hw'⟩ := entry a ha D N (by omega) Dpos
      ⟨j,hjN,by omega,hrout,hjump,hreflect⟩ empty
    obtain ⟨r,hr,hw⟩ := (decade_iff a i D).mp hw'
    exact empty r hr (incl (stable i r (by omega) hr hw))

private theorem late_witness {a : ℕ → ℕ} (h : Follows a) (hs : Function.Surjective a)
    {D d N : ℕ} (hd : d<10) (hN : 3≤N) (hn : 10*D+d ∉ Seen a N) :
    ∃ i : ℕ, N ≤ i+2 ∧ Witness a i D d := by
  obtain ⟨j,hj⟩ := hs (10*D+d)
  have hlate : N≤j := by by_contra! hbad; exact hn ⟨j,hbad,hj⟩
  have hid : j-2+2=j := by omega
  exact ⟨j-2,by omega,arrival h (by omega) hd (hid ▸ hj)⟩

/-- The two numerical conditions are necessary as well as sufficient. Every
actual arrival supplies its underlying raw arithmetic witness. -/
theorem necessary (h : type_of% @OMA.S_oeis_a367646.main) : H1 ∧ H2 := by
  constructor
  · intro a ha D N hN _ _ hempty
    have hs := h a ha.1 ha.2.1 ha.2.2
    obtain ⟨i,hi,hw⟩ := late_witness ha hs (by decide : 0<10) hN (hempty 0 (by decide))
    exact ⟨i,hi,(decade_iff a i D).mpr ⟨0,by decide,hw⟩⟩
  · intro a ha D N hN _ hproper
    have hs := h a ha.1 ha.2.1 ha.2.2
    obtain ⟨d,hd,hmiss⟩ := hproper
    obtain ⟨i,hi,hw⟩ := late_witness ha hs hd hN hmiss
    exact ⟨i,d,hi,hd,hmiss,hw⟩

end OMA.R_oeis_a367646_R1
