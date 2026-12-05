import OMAStatements.S_oeis_a381242

/-!
# No nine in McCarty's product-substring sequence

McCarty's March 2025 entry supplies the greedy substring definition and the
earlier digit restrictions. We force every 2(10^k+1), so any two distinct
two-digit windows of the double of a term must admit a clean sum for at
least one incoming carry. The five verified multipliers and two low square
digits then exclude a nine. The finite state table allows forgetting some
old windows. Every outgoing transition of every certificate row is checked
and every retained window must actually occur in the input.
-/

namespace McCarty
open OMA.S_oeis_a381242

def Clean (x : ℕ) : Prop := 2 ∉ Nat.digits 10 x ∧ 3 ∉ Nat.digits 10 x

theorem digit_mem {x i : ℕ} (hx : 0 < x / 10^i) :
    x / 10^i % 10 ∈ Nat.digits 10 x := by
  induction i generalizing x with
  | zero =>
    simp only [pow_zero,Nat.div_one] at *
    rw [Nat.digits_eq_cons_digits_div (by decide) (by omega : x ≠ 0)]
    simp
  | succ i ih =>
    rw [pow_succ',← Nat.div_div_eq_div_mul] at hx ⊢
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    exact List.mem_cons_of_mem _ (ih hx)

theorem clean_digit {x : ℕ} (h : Clean x) (i : ℕ) :
    x/10^i%10 ≠ 2 ∧ x/10^i%10 ≠ 3 := by
  by_cases hz : x/10^i=0
  · simp [hz]
  have hm := digit_mem (lt_of_le_of_ne (Nat.zero_le _) (Ne.symm hz))
  constructor <;> intro he
  · exact h.1 (he ▸ hm)
  · exact h.2 (he ▸ hm)

theorem forbidden_band {x i c : ℕ} (h : Clean x)
    (lo : (10*c+2)*10^i ≤ x) (hi : x < (10*c+4)*10^i) : False := by
  have hp : 0 < 10^i := by positivity
  have h1 := (Nat.le_div_iff_mul_le hp).mpr lo
  have h2 := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have hf := clean_digit h i
  omega

theorem leading {x l : ℕ} (hm : 10^l ≤ x) (hM : x < 10*10^l)
    (h₂ : Clean (2*x)) (h₃ : Clean (3*x)) (hs : Clean (x*x)) :
    2*10^l ≤ x ∧ x < 4*10^l := by
  set p := 10^l with hp
  have pos : 0<p := by positivity
  constructor
  · by_contra! hn
    apply forbidden_band (i:=l) (c:=0) h₂ <;> omega
  · by_contra! hn
    by_cases ha : 2*x < 9*p
    · apply forbidden_band (i:=l) (c:=1) h₃ <;> omega
    by_cases hb : x < 6*p
    · have hlow := Nat.mul_self_le_mul_self (show 9*p ≤ 2*x by omega)
      have hhigh := Nat.mul_self_lt_mul_self hb
      apply forbidden_band (i:=2*l+1) (c:=0) hs <;> rw [pow_succ,two_mul,pow_add,←hp] <;> nlinarith
    by_cases hc : x < 7*p
    · apply forbidden_band (i:=l) (c:=1) h₂ <;> omega
    · apply forbidden_band (i:=l+1) (c:=0) h₃ <;> rw [pow_succ,←hp] <;> omega

theorem digit23_of_leading {x l : ℕ} (hl : 2*10^l ≤ x) (hu : x<4*10^l) :
    2 ∈ Nat.digits 10 x ∨ 3 ∈ Nat.digits 10 x := by
  by_contra! hf
  exact forbidden_band (i:=l) (c:=0) hf hl hu

theorem shift_clean {x : ℕ} (hx : 0 < x) (h : Clean x) (k : ℕ) : Clean (10^k*x) := by
  simpa [Clean,Nat.digits_base_pow_mul (by decide : 1<10) hx] using h

theorem repeat_clean {x k : ℕ} (hx : 0<x) (hk : x<10^k) (h : Clean x) :
    Clean ((10^k+1)*x) := by
  have hl := (Nat.digits_length_le_iff (by decide : 1<10) x).mpr hk
  have he := Nat.digits_append_zeroes_append_digits (b:=10) (n:=x) (k:=k-(Nat.digits 10 x).length)
    (by decide) hx
  rw [Nat.add_sub_of_le hl] at he
  rw [show (10^k+1)*x=x+10^k*x by ring, Clean, ←he]
  simpa [Clean] using h

end McCarty

namespace McCarty
open OMA.S_oeis_a381242
noncomputable abbrev seq (n : ℕ) := next (terms n)

theorem valid_mono {L M : List ℕ} (v : Valid M) (sub : L ⊆ M) : Valid L :=
  fun _ hx _ hy _ hz => v _ (sub hx) _ (sub hy) _ (sub hz)

theorem clean_prod {L : List ℕ} (v : Valid L) (two : 2∈L) (three : 3∈L)
    {x y : ℕ} (hx : x∈L) (hy : y∈L) : Clean (x*y) := by
  constructor
  · intro hc
    exact v 2 two x hx y hy (by simpa [Nat.digits_of_lt 10 2 (by decide) (by decide),
      List.singleton_infix_iff] using hc)
  · intro hc
    exact v 3 three x hx y hy (by simpa [Nat.digits_of_lt 10 3 (by decide) (by decide),
      List.singleton_infix_iff] using hc)

theorem significant {x : ℕ} (hx : 0<x) (a : Clean (2*x)) (b : Clean (3*x))
    (c : Clean (x*x)) : 2 ∈ Nat.digits 10 x ∨ 3 ∈ Nat.digits 10 x :=
  by
   have z := leading (Nat.pow_log_le_self 10 hx.ne') (by simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<10) x) a b c
   exact digit23_of_leading z.1 z.2

theorem valid_of_products {L : List ℕ} (two : 2∈L) (three : 3∈L)
    (pos : ∀ x∈L, 0<x) (h : ∀ x∈L, ∀ y∈L, Clean (x*y)) : Valid L := by
  intro x hx y hy z hz infx
  rcases significant (pos x hx) (h _ two _ hx) (h _ three _ hx) (h _ hx _ hx) with h₂|h₃
  · exact (h _ hy _ hz).1 (infx.subset h₂)
  · exact (h _ hy _ hz).2 (infx.subset h₃)

theorem extend {L : List ℕ} (v : Valid L) (two : 2∈L) (three : 3∈L) (pos : ∀ x∈L, 0<x)
    {t : ℕ} (ht : 0<t) (self : Clean (t*t)) (cross : ∀ x∈L, Clean (t*x)) : Valid (t::L) := by
  apply valid_of_products (List.mem_cons_of_mem _ two) (List.mem_cons_of_mem _ three)
  · intro x hx; rcases List.mem_cons.mp hx with rfl|hx
    · exact ht
    · exact pos _ hx
  · intro x hx y hy
    rcases List.mem_cons.mp hx with e|hx <;> rcases List.mem_cons.mp hy with f|hy
    · simpa [e,f] using self
    · simpa [e] using cross _ hy
    · simpa [f,mul_comm] using cross _ hx
    · exact clean_prod v two three hx hy

def Eligible (L : List ℕ) (x : ℕ) : Prop := 1<x ∧ x∉L ∧ Valid (x::L)

theorem selected {L : List ℕ} {k : ℕ} (ok : Eligible L k) :
    Eligible L (next L) ∧ next L ≤ k :=
  ⟨Nat.sInf_mem (s:={x | Eligible L x}) ⟨k,ok⟩,Nat.sInf_le (s:={x | Eligible L x}) ok⟩

instance validDec (L : List ℕ) : Decidable (Valid L) := by unfold Valid; infer_instance
instance cleanDec (n : ℕ) : Decidable (Clean n) := by unfold Clean; infer_instance

theorem base : terms 2 = [2,3] := by
  have v2 : Valid [2] := by decide +kernel
  have e2 : Eligible [] 2 := ⟨by decide,by decide,v2⟩
  obtain ⟨⟨h,_,_⟩,h'⟩ := selected e2
  have two : next [] = 2 := by omega
  have v3 : Valid [3,2] := by decide +kernel
  have e3 : Eligible [2] 3 := ⟨by decide,by decide,v3⟩
  obtain ⟨⟨h,hn,_⟩,h'⟩ := selected e3
  have three : next [2] = 3 := by simp at hn; omega
  simp [terms,two,three]

theorem subset_terms {m n : ℕ} (h : m ≤ n) : terms m ⊆ terms n := by
  induction h with
  | refl => exact fun _ h => h
  | step _ ih => exact fun _ h => List.mem_append_left _ (ih h)

theorem mem_terms {n i : ℕ} (h : i<n) : seq i ∈ terms n :=
  subset_terms h (by simp [seq,terms])

theorem sum_bound {x : ℕ} {L : List ℕ} (h : x∈L) : x ≤ L.sum := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · simpa using (Nat.le_add_left L.sum a |> (ih h).trans)

theorem next_exists {L : List ℕ} (v : Valid L) (two : 2∈L) (three : 3∈L)
    (pos : ∀ x∈L, 0<x) : ∃ k, Eligible L k := by
  let e := L.sum+1
  have hp : L.sum < 10^e := (Nat.lt_pow_self (n:=L.sum) (by decide : 1<10)).trans_le
    (pow_le_pow_right₀ (by decide : 1≤10) (by dsimp [e]; omega))
  let t := 10^e*2
  have gt : L.sum<t := by dsimp [t]; omega
  have hp0 : 0 < 10^e := by positivity
  refine ⟨t,by dsimp [t]; omega,
    fun ht => (not_le_of_gt gt) (sum_bound ht),extend v two three pos (by omega) ?_ ?_⟩
  · have := shift_clean (x:=4) (by decide) (by decide +kernel) (e+e)
    convert this using 1; dsimp [t]; rw [pow_add]; ring
  · intro x hx
    simpa [t,mul_assoc] using shift_clean (x:=2*x) (by have := pos x hx; omega)
      (clean_prod v two three two hx) e

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem constants {n : ℕ} (hn : 2≤n) : 2 ∈ terms n ∧ 3 ∈ terms n :=
  ⟨subset_terms hn (by rw [base]; decide), subset_terms hn (by rw [base]; decide)⟩

theorem good {n : ℕ} (hn : 2≤n) : Valid (terms n) ∧ ∀ x∈terms n, 1<x := by
  induction n,hn using Nat.le_induction with
  | base =>
    rw [base]
    exact ⟨by decide +kernel, by decide +kernel⟩
  | succ n hn ih =>
    obtain ⟨two,three⟩ := constants hn
    obtain ⟨k,hk⟩ := next_exists ih.1 two three (fun x hx => (ih.2 x hx).trans_le' (by decide : 0≤1))
    obtain ⟨⟨hs,_,hv⟩,_⟩ := selected hk
    have sub : terms (n+1) ⊆ seq n :: terms n := by
      intro x hx
      simpa [terms,seq,or_comm] using hx
    refine ⟨valid_mono hv sub,?_⟩
    intro x hx
    rcases List.mem_cons.mp (sub hx) with rfl|hx
    · exact hs
    · exact ih.2 _ hx

theorem older_good (n : ℕ) : Valid (terms n) ∧ ∀ x∈terms n, 1<x := by
  obtain hn|hn := le_total 2 n
  · exact good hn
  · have h := good (n:=2) (by decide)
    exact ⟨valid_mono h.1 (subset_terms hn),fun x hx => h.2 x (subset_terms hn hx)⟩

theorem eligible (n : ℕ) : Eligible (terms n) (seq n) := by
  by_cases hn : 2≤n
  · obtain ⟨k,hk⟩ := next_exists (good hn).1 (constants hn).1 (constants hn).2
      (fun x hx => by have := (good hn).2 x hx; omega)
    exact (selected hk).1
  · have one : terms 1 = [2] := by
      have hh := base
      change terms 1 ++ [seq 1] = [2,3] at hh
      change [seq 0] = [2]
      change [seq 0,seq 1] = [2,3] at hh
      simpa using congrArg List.head? hh
    have zer : seq 0 = 2 := by simpa [terms,seq] using one
    have fir : seq 1 = 3 := by
      have hh := base
      change terms 1 ++ [seq 1] = [2,3] at hh
      simpa [one] using hh
    interval_cases n
    · rw [zer]; exact ⟨by decide,by decide,by decide +kernel⟩
    · rw [fir,one]; exact ⟨by decide,by decide,by decide +kernel⟩

theorem seq_strict : StrictMono seq := by
  intro i j hij
  obtain ⟨hj,hnj,hvj⟩ := eligible j
  have sub := subset_terms hij.le
  have ok : Eligible (terms i) (seq j) :=
    ⟨hj,fun h => hnj (sub h),valid_mono hvj (by
      intro x hx; rcases List.mem_cons.mp hx with rfl|hx
      · simp
      · exact List.mem_cons_of_mem _ (sub hx))⟩
  have hne : seq i ≠ seq j := fun he => hnj (he ▸ mem_terms hij)
  exact lt_of_le_of_ne (selected ok).2 hne

theorem member_earlier {x n : ℕ} (hx : x∈terms n) : ∃ j<n, seq j=x := by
  induction n with
  | zero => simp [terms] at hx
  | succ n ih =>
    change x∈terms n ++ [seq n] at hx
    simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with hx|rfl
    · obtain ⟨j,hj,eq⟩ := ih hx
      exact ⟨j,by omega,eq⟩
    · exact ⟨n,by omega,rfl⟩

theorem seq_products (i j : ℕ) : Clean (seq i * seq j) := by
  let n := max i j+2
  have hi : i<n := by dsimp [n]; omega
  have hj : j<n := by dsimp [n]; omega
  have h : 2≤n := by dsimp [n]; omega
  exact clean_prod (good h).1 (constants h).1 (constants h).2 (mem_terms hi) (mem_terms hj)

theorem leading_seq {x : ℕ} {n : ℕ} (hx : x∈terms n) :
    2*10^(Nat.log 10 x)≤x ∧ x<4*10^(Nat.log 10 x) := by
  let m := n+2
  have hn : 2 ≤ m := by dsimp [m]; omega
  have hv := (good hn).1
  have hm : x∈terms m := subset_terms (show n ≤ m by dsimp [m]; omega) hx
  have hpos : 0<x := by have := (good hn).2 x hm; omega
  have hc {u v : ℕ} (hu : u ∈ terms m) (hv' : v ∈ terms m) := clean_prod hv (constants hn).1 (constants hn).2 hu hv'
  exact leading (Nat.pow_log_le_self _ hpos.ne') (by simpa [pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1<10) x)
    (hc (constants hn).1 hm) (hc (constants hn).2 hm) (hc hm hm)

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem join_clean {u v k : ℕ} (hv : 0<v) (bound : u<10^k) (hu : Clean u) (hc : Clean v) :
    Clean (u+10^k*v) := by
  have hl := (Nat.digits_length_le_iff (by decide : 1<10) u).mpr bound
  have eq := Nat.digits_append_zeroes_append_digits (b:=10) (n:=u) (k:=k-(Nat.digits 10 u).length)
    (by decide) hv
  rw [Nat.add_sub_of_le hl] at eq
  simp [Clean,←eq] at hu hc ⊢
  tauto

theorem sparse_square {k : ℕ} (hk : 0<k) :
    Clean ((2*(10^k+1))*(2*(10^k+1))) := by
  have big : 10 ≤ 10^k := by simpa using (pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) hk)
  have j := join_clean (k:=k) (u:=8) (v:=4) (by decide) (by omega)
    (by decide +kernel) (by decide +kernel)
  have j' := join_clean (k:=k) (u:=4) (v:=8+10^k*4) (by positivity) (by omega) (by decide +kernel) j
  convert j' using 1; ring

theorem forced_term {k : ℕ} (hk : 0<k) : ∃ j, seq j=2*(10^k+1) := by
  let t := 2*(10^k+1)
  have big : 10≤10^k := by simpa using (pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) hk)
  have ex : ∃ i, t ≤ seq i := ⟨t,seq_strict.id_le t⟩
  let n := Nat.find ex
  have hn : t ≤ seq n := Nat.find_spec ex
  have before : ∀ j<n, seq j < t := fun j hj => lt_of_not_ge (Nat.find_min ex hj)
  have first : seq 0=2 ∧ seq 1=3 := by
    have eq := base
    change [seq 0,seq 1]=[2,3] at eq
    simpa using eq
  have hn2 : 2 ≤ n := by
    by_contra! hh
    dsimp [t] at hn
    rcases (show n=0 ∨ n=1 by omega) with ez|ez <;> rw [ez] at hn <;> omega
  obtain ⟨two,three⟩ := constants hn2
  obtain ⟨valid,pos⟩ := good hn2
  have prior : ∀ x∈terms n, x < t := by
    intro x hx; obtain ⟨j,hj,rfl⟩ := member_earlier hx
    exact before j hj
  have tc : ∀ x∈terms n, Clean (t*x) := by
    intro x hx
    have hp := pos x hx
    have h2 := clean_prod valid two three two hx
    by_cases small : x<10^k
    · have hlog : Nat.log 10 x < k := by
        have := Nat.pow_log_le_self 10 (show x≠0 by omega)
        by_contra! hh
        have := pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) hh
        omega
      have bound := (leading_seq hx).2
      have maxpow := pow_le_pow_right₀ (by decide : 1≤(10:ℕ)) (show Nat.log 10 x+1 ≤ k by omega)
      rw [pow_succ] at maxpow
      have hh := repeat_clean (x:=2*x) (k:=k) (by omega) (by omega) h2
      simpa [t,mul_assoc,mul_comm,mul_left_comm] using hh
    · have lt := prior x hx
      change x<2*(10^k+1) at lt
      have hl := (leading (l:=k) (x:=x) (by omega) (by omega) h2
        (clean_prod valid two three three hx) (clean_prod valid two three hx hx)).1
      have xeq : x=2*10^k := by
        have hd := (clean_digit h2 0).1
        simp only [pow_zero,Nat.div_one] at hd
        have hm : 10 ∣ 10^k := dvd_pow_self _ hk.ne'
        omega
      rw [xeq]
      have r := repeat_clean (k:=k) (x:=4) (by decide) (by omega) (by decide +kernel)
      have hr := shift_clean (x:=(10^k+1)*4) (by positivity) r k
      convert hr using 1; dsimp [t]; ring
  have goodT : Eligible (terms n) t :=
    ⟨by dsimp [t]; omega, fun ht => (Nat.lt_irrefl _) (prior t ht),
    extend valid two three (fun x hx => by have := pos x hx; omega)
      (by dsimp [t]; omega) (sparse_square hk) tc⟩
  exact ⟨n,le_antisymm (selected goodT).2 hn⟩
end McCarty

namespace McCarty

theorem window_ok (x : ℕ) (h : ∀ k : ℕ, 0<k → Clean ((1+10^k)*(2*x)))
    (a b : ℕ) (hab : a<b) :
    ∃ c : ℕ, c≤1 ∧
      (((100*(2*x)/10^a%100)+(100*(2*x)/10^b%100)+c)/10%10 ≠ 2) ∧
      (((100*(2*x)/10^a%100)+(100*(2*x)/10^b%100)+c)/10%10 ≠ 3) := by
  let y := 100*(2*x)
  let k := b-a
  let s := 10^k
  let t := 10^b
  have kp : 0<k := by dsimp [k]; omega
  have he : t = s*10^a := by
    dsimp [t,s]; rw [←pow_add]; congr 1; dsimp [k]; omega
  have sp : 0<s := by dsimp [s]; positivity
  have tp : 0<t := by dsimp [t]; positivity
  have hq : s*y/t = y/10^a := by rw [he,Nat.mul_div_mul_left _ _ sp]
  have hz : Clean (y+s*y) := by
    by_cases hx : x=0
    · simp [hx,y,Clean]
    · have hc := shift_clean (x:=(1+10^k)*(2*x)) (by positivity) (h k kp) 2
      convert hc using 1; dsimp [y,s]; ring
  have hf := clean_digit hz (b+1)
  rw [pow_succ,←Nat.div_div_eq_div_mul] at hf
  change (y+s*y)/t/10%10 ≠ 2 ∧ (y+s*y)/t/10%10 ≠ 3 at hf
  let c := (y%t + (s*y)%t)/t
  have cy : c ≤ 1 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul tp).mpr
    have := Nat.mod_lt y tp
    have := Nat.mod_lt (s*y) tp
    omega
  have eq : (y+s*y)/t = y/t + (s*y)/t + c := by
    have hsum : y+s*y = t*(y/t+(s*y)/t)+(y%t+(s*y)%t) := by
      have hy := Nat.mod_add_div y t
      have hy' := Nat.mod_add_div (s*y) t
      rw [Nat.mul_add]; omega
    rw [hsum,Nat.mul_add_div tp]
  rw [eq,hq] at hf
  refine ⟨c,cy,?_⟩
  change (y/10^a%100+y/t%100+c)/10%10 ≠ 2 ∧ (y/10^a%100+y/t%100+c)/10%10 ≠ 3
  omega

theorem strip_clean {n : ℕ} (hn : Clean (10*n)) : Clean n := by
  by_cases h : n=0
  · simp [h,Clean]
  · simpa [Clean,Nat.digits_base_mul (by decide : 1<10) (Nat.pos_of_ne_zero h)] using hn

theorem normalize (x : ℕ) (hx : 0<x) :
    ∃ u j : ℕ, 0<u ∧ u%10≠0 ∧ x=10^j*u := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hd : x%10=0
    · have hu : 0<x/10 := by omega
      obtain ⟨u,j,hp,hm,he⟩ := ih (x/10) (Nat.div_lt_self hx (by decide)) hu
      exact ⟨u,j+1,hp,hm,by rw [pow_succ]; nlinarith [Nat.mod_add_div x 10,congrArg (fun z => 10*z) he]⟩
    · exact ⟨x,0,hx,hd,by simp⟩

theorem unshift_clean {n : ℕ} (j : ℕ) (h : Clean (10^j*n)) : Clean n := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    exact ih (strip_clean (by convert h using 1; rw [pow_succ]; ring))

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem prefix_step {n k lo : ℕ} {L : List ℕ} (prev : terms n=L) (two : 2∈L) (three : 3∈L)
    (last : lo∈L) (hk : 1<k ∧ k∉L ∧ Clean (k*k) ∧ ∀ m∈L, Clean (k*m))
    (no : ∀ i : Fin (k-lo-1), ¬Clean ((lo+1+i.val)*(lo+1+i.val)) ∨
      ∃ m∈L, ¬Clean (m*(lo+1+i.val))) : terms (n+1)=L++[k] := by
  subst L
  have hn := eligible n
  have h := older_good n
  have ok : Eligible (terms n) k := ⟨hk.1,hk.2.1,extend h.1 two three
    (fun x hx => by have := h.2 x hx; omega) (by omega) hk.2.2.1 hk.2.2.2⟩
  have le := (selected ok).2
  change seq n≤k at le
  have eq : seq n=k := by
    by_contra! hh
    have hi : seq n<k := by omega
    obtain ⟨j,hj,hl⟩ := member_earlier last
    have greater : lo<seq n := hl ▸ seq_strict hj
    let i : Fin (k-lo-1) := ⟨seq n-lo-1,by omega⟩
    have eval : lo+1+i.val=seq n := by dsimp [i]; omega
    have bad := no i
    rw [eval] at bad
    obtain h|⟨m,hm,h⟩ := bad
    · exact h (seq_products n n)
    · obtain ⟨u,_,rfl⟩ := member_earlier hm
      exact h (seq_products u n)
  simp [terms,←eq,seq]

theorem prefix3 : terms 3 = [2,3,20] := by
  apply prefix_step (n:=2) (k:=20) (lo:=3) base (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix4 : terms 4 = [2,3,20,22] := by
  apply prefix_step (n:=3) (k:=22) (lo:=20) prefix3 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix5 : terms 5 = [2,3,20,22,28] := by
  apply prefix_step (n:=4) (k:=28) (lo:=22) prefix4 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix6 : terms 6 = [2,3,20,22,28,30] := by
  apply prefix_step (n:=5) (k:=30) (lo:=28) prefix5 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix7 : terms 7 = [2,3,20,22,28,30,200] := by
  apply prefix_step (n:=6) (k:=200) (lo:=30) prefix6 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix8 : terms 8 = [2,3,20,22,28,30,200,202] := by
  apply prefix_step (n:=7) (k:=202) (lo:=200) prefix7 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix9 : terms 9 = [2,3,20,22,28,30,200,202,220] := by
  apply prefix_step (n:=8) (k:=220) (lo:=202) prefix8 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix10 : terms 10 = [2,3,20,22,28,30,200,202,220,248] := by
  apply prefix_step (n:=9) (k:=248) (lo:=220) prefix9 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix11 : terms 11 = [2,3,20,22,28,30,200,202,220,248,280] := by
  apply prefix_step (n:=10) (k:=280) (lo:=248) prefix10 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix12 : terms 12 = [2,3,20,22,28,30,200,202,220,248,280,300] := by
  apply prefix_step (n:=11) (k:=300) (lo:=280) prefix11 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix13 : terms 13 = [2,3,20,22,28,30,200,202,220,248,280,300,2000] := by
  apply prefix_step (n:=12) (k:=2000) (lo:=300) prefix12 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix14 : terms 14 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002] := by
  apply prefix_step (n:=13) (k:=2002) (lo:=2000) prefix13 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix15 : terms 15 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020] := by
  apply prefix_step (n:=14) (k:=2020) (lo:=2002) prefix14 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix16 : terms 16 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022] := by
  apply prefix_step (n:=15) (k:=2022) (lo:=2020) prefix15 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix17 : terms 17 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200] := by
  apply prefix_step (n:=16) (k:=2200) (lo:=2022) prefix16 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix18 : terms 18 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480] := by
  apply prefix_step (n:=17) (k:=2480) (lo:=2200) prefix17 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix19 : terms 19 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800] := by
  apply prefix_step (n:=18) (k:=2800) (lo:=2480) prefix18 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix20 : terms 20 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800,3000] := by
  apply prefix_step (n:=19) (k:=3000) (lo:=2800) prefix19 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix21 : terms 21 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800,3000,3252] := by
  apply prefix_step (n:=20) (k:=3252) (lo:=3000) prefix20 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem prefix22 : terms 22 = [2,3,20,22,28,30,200,202,220,248,280,300,2000,2002,2020,2022,2200,2480,2800,3000,3252,3272] := by
  apply prefix_step (n:=21) (k:=3272) (lo:=3252) prefix21 (by decide) (by decide) (by decide)
  · decide +kernel
  · decide +kernel

theorem early_multipliers : ∀ m∈([2,3,28,248,3272] : List ℕ), ∃ j, seq j=m := by
  intro m hm
  have sub : ([2,3,28,248,3272] : List ℕ) ⊆ terms 22 := by rw [prefix22]; decide
  obtain ⟨j,_,hj⟩ := member_earlier (sub hm)
  exact ⟨j,hj⟩

end McCarty

namespace McCarty.Nine

def mult : Fin 5 → ℕ := ![2,3,28,248,3272]

structure State where
  carry : Fin 5 → ℕ
  prev : ℕ
  nine : Bool
  tag : ℕ
  hist : List ℕ

def row (a b c d e p : ℕ) (s : Bool) (t : ℕ) (xs : List ℕ) : State :=
  ⟨![a,b,c,d,e],p,s,t,xs⟩

def start := row 0 0 0 0 0 0 false 11 [0]

def safe (d : ℕ) := (d % 10 != 2) && (d % 10 != 3)
def compatible (u v : ℕ) := safe ((u+v)/10) || safe ((u+v+1)/10)

def column (s : State) (d : ℕ) (m : Fin 5) := mult m*d+s.carry m
def window (s : State) (d : ℕ) := 10*(column s d 0%10)+s.prev

def tagOK (t d : ℕ) := if t=11 then d != 0 && safe (d*d)
  else if t<10 then safe (((10*d+t)^2)/10) else true

def tagAfter (t d : ℕ) := if t=11 then d else 10

def allowed (s : State) (d : ℕ) :=
  tagOK s.tag d && decide (∀ m : Fin 5, safe (column s d m)=true) &&
    s.hist.all (fun v=>compatible v (window s d))

def covers (s t : State) (d : ℕ) :=
  decide (∀ m : Fin 5, t.carry m=column s d m/10) &&
    (t.prev==column s d 0%10) && (t.nine==(s.nine || d==9)) &&
    (t.tag==tagAfter s.tag d) && t.hist.all (fun v=> (window s d :: s.hist).contains v)

def goodEnd (s : State) := !(s.nine && (s.prev==0) && decide (∀ m : Fin 5,s.carry m=0))

end McCarty.Nine

namespace McCarty.Nine
private def stateAt_0 (i : ℕ) : State :=
match i with
  | 0 => row 0 0 0 0 0 0 false 10 [0,4,40]
  | 1 => row 0 0 0 0 0 0 false 10 [0,5,40,44,54]
  | 2 => row 0 0 0 0 0 0 false 10 [0,6,60]
  | 3 => row 0 0 0 0 0 0 false 10 [0,5,56,60]
  | 4 => row 0 0 0 0 0 0 false 10 [0,6,40,44,54,65]
  | 5 => row 0 0 0 0 0 0 false 10 [0,4,49,60,96]
  | 6 => row 0 0 0 0 0 0 false 11 [0]
  | 7 => row 0 0 0 0 1 0 false 10 [0,4,6,40,64]
  | 8 => row 0 0 0 0 1 0 false 10 [0,5,6,10,40,41,44,54,64]
  | 9 => row 0 0 0 0 1 0 false 10 [0,4,6,40,50,65]
  | 10 => row 0 0 0 0 1 0 false 10 [0,4,6,40,54,65]
  | 11 => row 0 0 0 0 1 0 false 10 [0,6,40,44,54,65]
  | 12 => row 0 0 0 0 1 0 false 10 [0,4,7,40,70]
  | 13 => row 0 0 0 0 1 0 false 10 [0,4,7,10,40,71]
  | 14 => row 0 0 0 0 6 0 false 10 [0,4,40]
  | 15 => row 0 0 0 0 6 0 false 10 [0,4,6,10,41,60]
  | 16 => row 0 0 0 0 6 0 false 10 [0,4,5,10,41,56,60]
  | 17 => row 0 0 0 0 7 0 false 10 [0,4,40,44]
  | 18 => row 0 0 0 0 7 0 false 10 [0,4,10,40,46,61]
  | 19 => row 0 0 0 0 7 0 false 10 [0,4,40,46,64]
  | 20 => row 0 0 0 0 7 0 false 10 [0,4,40,46,50,65]
  | 21 => row 0 0 0 0 7 0 false 10 [0,4,14,40,46,51,65]
  | 22 => row 0 0 0 0 7 0 false 10 [0,4,40,46,54,65]
  | 23 => row 0 0 0 0 7 0 false 10 [0,4,10,40,47,71]
  | 24 => row 0 0 0 0 8 0 false 10 [0,4,5,40,54]
  | 25 => row 0 0 0 0 8 0 false 10 [0,5,40,44,54]
  | 26 => row 0 0 0 0 8 0 false 10 [0,5,6,10,41,54,60]
  | 27 => row 0 0 0 0 8 0 false 10 [0,5,10,41,54,56,60]
  | 28 => row 0 0 0 0 8 0 false 10 [0,4,49,60,96]
  | 29 => row 0 0 0 0 9 0 false 10 [0,6,60]
  | 30 => row 0 0 0 0 9 0 false 10 [0,5,56,60]
  | 31 => row 0 0 0 0 9 0 false 10 [0,4,6,10,40,61]
  | _ => row 0 0 0 0 9 0 false 10 [0,4,6,10,40,61]

private def stateAt_32 (i : ℕ) : State :=
match i with
  | 32 => row 0 0 0 0 9 0 false 10 [0,5,6,10,40,44,54,61]
  | 33 => row 0 0 0 0 9 0 false 10 [0,4,5,10,40,56,61]
  | 34 => row 0 0 0 0 9 0 false 10 [0,5,10,40,44,54,56,61]
  | 35 => row 0 0 0 0 10 0 false 10 [0,4,6,40,64]
  | 36 => row 0 0 0 0 10 0 false 10 [0,5,6,10,40,41,44,54,64]
  | 37 => row 0 0 0 0 10 0 false 10 [0,4,6,40,50,65]
  | 38 => row 0 0 0 0 10 0 false 10 [0,4,6,40,54,65]
  | 39 => row 0 0 0 0 10 0 false 10 [0,6,40,44,54,65]
  | 40 => row 0 0 0 0 11 0 false 10 [0,4,7,40,70]
  | 41 => row 0 0 0 0 11 0 false 10 [0,4,7,10,40,71]
  | 42 => row 0 0 0 0 12 0 false 10 [0,4,7,40,64,76]
  | 43 => row 0 0 0 0 12 0 false 10 [0,4,7,40,70,77]
  | 44 => row 0 0 0 0 12 0 true 10 [0,6,7,10,60,79,91]
  | 45 => row 0 0 0 0 12 0 true 10 [0,7,10,60,79,89,91,96,98]
  | 46 => row 0 0 0 0 12 0 true 10 [0,7,10,60,79,91,96,99]
  | 47 => row 0 0 0 0 13 0 true 10 [0,7,60,79,89,96,98]
  | 48 => row 0 0 0 0 13 0 true 10 [0,6,7,60,79,90,99]
  | 49 => row 0 0 0 0 13 0 true 10 [0,7,60,79,96,99]
  | 50 => row 0 0 0 0 13 0 true 10 [0,6,7,10,60,79,91,97,99]
  | 51 => row 0 0 0 4 65 0 false 10 [0,4,40]
  | 52 => row 0 0 0 5 66 0 false 10 [0,4,40]
  | 53 => row 0 0 0 5 67 0 false 10 [0,4,10,40,41]
  | 54 => row 0 0 0 5 67 0 false 10 [0,4,6,10,41,60]
  | 55 => row 0 0 0 5 67 0 false 10 [0,4,5,10,41,56,60]
  | 56 => row 0 0 0 5 71 0 false 10 [0,4,40,44]
  | 57 => row 0 0 0 5 72 0 false 10 [0,4,40,44]
  | 58 => row 0 0 0 5 72 0 false 10 [0,4,6,10,41,44,60]
  | 59 => row 0 0 0 5 72 0 false 10 [0,4,5,10,41,44,56,60]
  | 60 => row 0 0 0 5 75 0 false 10 [0,4,10,40,46,61]
  | 61 => row 0 0 0 5 75 0 false 10 [0,4,40,46,64]
  | 62 => row 0 0 0 5 76 0 false 10 [0,4,40,46,50,65]
  | 63 => row 0 0 0 5 76 0 false 10 [0,4,14,40,46,51,65]
  | _ => row 0 0 0 5 76 0 false 10 [0,4,14,40,46,51,65]

private def stateAt_64 (i : ℕ) : State :=
match i with
  | 64 => row 0 0 0 5 76 0 false 10 [0,4,40,46,54,65]
  | 65 => row 0 0 0 5 77 0 false 10 [0,4,10,40,47,71]
  | 66 => row 0 0 0 6 81 0 false 10 [0,4,49,60,96]
  | 67 => row 0 0 0 6 88 0 false 10 [0,4,5,40,54]
  | 68 => row 0 0 0 6 88 0 false 10 [0,5,40,44,54]
  | 69 => row 0 0 0 6 88 0 false 10 [0,5,6,10,41,54,60]
  | 70 => row 0 0 0 6 88 0 false 10 [0,5,10,41,54,56,60]
  | 71 => row 0 0 0 6 89 0 false 10 [0,4,5,40,44,54]
  | 72 => row 0 0 0 6 89 0 false 10 [0,5,10,40,41,44,54]
  | 73 => row 0 0 0 6 89 0 false 10 [0,5,6,10,41,44,54,60]
  | 74 => row 0 0 0 6 89 0 false 10 [0,5,10,41,44,54,56,60]
  | 75 => row 0 0 0 6 89 0 false 10 [0,5,6,40,44,54,65]
  | 76 => row 0 0 0 6 89 0 false 10 [0,4,5,40,46,54,65]
  | 77 => row 0 0 0 6 89 0 false 10 [0,5,40,44,46,54,65]
  | 78 => row 0 0 0 6 91 0 false 10 [0,5,56,60]
  | 79 => row 0 0 0 6 91 0 false 10 [0,4,5,10,40,56,61]
  | 80 => row 0 0 0 6 91 0 false 10 [0,5,10,40,44,54,56,61]
  | 81 => row 0 0 0 7 98 0 false 10 [0,6,60]
  | 82 => row 0 0 0 7 99 0 false 10 [0,4,5,6,40,54,60]
  | 83 => row 0 0 0 7 99 0 false 10 [0,5,6,40,44,54,60]
  | 84 => row 0 0 0 7 99 0 false 10 [0,4,6,10,40,61]
  | 85 => row 0 0 0 7 99 0 false 10 [0,5,6,10,40,44,54,61]
  | 86 => row 0 0 0 7 104 0 false 10 [0,4,6,40,64]
  | 87 => row 0 0 0 7 104 0 false 10 [0,5,6,10,40,41,44,54,64]
  | 88 => row 0 0 0 8 106 0 false 10 [0,4,6,40,50,65]
  | 89 => row 0 0 0 8 106 0 false 10 [0,4,6,40,54,65]
  | 90 => row 0 0 0 8 106 0 false 10 [0,5,6,40,44,54,65]
  | 91 => row 0 0 0 8 107 0 false 10 [0,4,6,40,54,65]
  | 92 => row 0 0 0 8 107 0 false 10 [0,6,40,44,54,65]
  | 93 => row 0 0 0 8 114 0 false 10 [0,4,7,40,70]
  | 94 => row 0 0 0 8 115 0 false 10 [0,4,7,40,70]
  | 95 => row 0 0 0 8 116 0 false 10 [0,4,7,10,40,71]
  | _ => row 0 0 0 8 116 0 false 10 [0,4,7,10,40,71]

private def stateAt_96 (i : ℕ) : State :=
match i with
  | 96 => row 0 0 1 9 124 0 false 10 [0,4,7,40,64,76]
  | 97 => row 0 0 1 9 125 0 false 10 [0,4,7,10,40,41,64,76]
  | 98 => row 0 0 1 9 125 0 false 10 [0,4,7,40,70,77]
  | 99 => row 0 0 1 9 126 0 false 10 [0,4,7,40,70,77]
  | 100 => row 0 0 1 9 129 0 true 10 [0,6,7,10,60,79,91]
  | 101 => row 0 0 1 9 129 0 true 10 [0,7,10,60,79,89,91,96,98]
  | 102 => row 0 0 1 9 129 0 true 10 [0,7,10,60,79,91,96,99]
  | 103 => row 0 0 1 9 130 0 true 10 [0,7,60,79,89,96,98]
  | 104 => row 0 0 1 9 130 0 true 10 [0,6,7,60,79,90,99]
  | 105 => row 0 0 1 9 130 0 true 10 [0,7,60,79,96,99]
  | 106 => row 0 0 1 9 130 0 true 10 [0,6,7,10,60,79,91,97,99]
  | 107 => row 0 0 1 12 163 1 false 10 [0,4,10,40]
  | 108 => row 0 0 1 12 163 1 false 10 [0,5,10,40,44,54]
  | 109 => row 0 0 1 12 163 1 false 10 [0,6,10,60]
  | 110 => row 0 0 1 12 163 1 false 10 [0,5,10,56,60]
  | 111 => row 0 0 1 12 163 1 false 10 [0,6,10,40,44,54,65]
  | 112 => row 0 0 1 12 163 1 false 10 [0,4,10,49,60,96]
  | 113 => row 0 0 1 12 164 1 false 10 [0,4,5,10,40,54]
  | 114 => row 0 0 1 12 164 1 false 10 [0,5,10,40,44,54]
  | 115 => row 0 0 1 12 164 1 false 10 [0,6,10,60]
  | 116 => row 0 0 1 12 164 1 false 10 [0,5,10,56,60]
  | 117 => row 0 0 1 12 164 1 false 10 [0,4,6,10,40,64]
  | 118 => row 0 0 1 12 164 1 false 10 [0,4,6,10,40,50,65]
  | 119 => row 0 0 1 12 164 1 false 10 [0,4,6,10,40,54,65]
  | 120 => row 0 0 1 12 164 1 false 10 [0,6,10,40,44,54,65]
  | 121 => row 0 0 1 12 164 1 false 10 [0,4,7,10,40,70]
  | 122 => row 0 0 1 12 164 1 false 10 [0,4,7,10,40,64,76]
  | 123 => row 0 0 1 12 164 1 false 10 [0,4,10,49,60,96]
  | 124 => row 0 0 1 12 164 1 true 10 [0,7,10,60,79,89,96,98]
  | 125 => row 0 0 1 12 164 1 true 10 [0,6,7,10,60,79,90,99]
  | 126 => row 0 0 1 12 164 1 true 10 [0,7,10,60,79,96,99]
  | 127 => row 0 0 1 12 170 1 false 10 [0,4,10,40]
  | _ => row 0 0 1 12 170 1 false 10 [0,4,10,40]

private def stateAt_128 (i : ℕ) : State :=
match i with
  | 128 => row 0 0 1 12 171 1 false 10 [0,4,10,40,46,64]
  | 129 => row 0 0 1 13 171 1 false 10 [0,4,10,49,60,96]
  | 130 => row 0 0 1 13 172 1 false 10 [0,4,5,10,40,54]
  | 131 => row 0 0 1 13 172 1 false 10 [0,5,10,40,44,54]
  | 132 => row 0 0 1 13 172 1 false 10 [0,5,10,56,60]
  | 133 => row 0 0 1 13 173 1 false 10 [0,6,10,60]
  | 134 => row 0 0 1 13 174 1 false 10 [0,4,6,10,40,64]
  | 135 => row 0 0 5 49 654 4 false 2 [0,40]
  | 136 => row 0 0 5 49 654 4 false 10 [0,4,40]
  | 137 => row 0 0 5 49 654 4 false 10 [0,5,40,44,54]
  | 138 => row 0 0 5 49 654 4 false 10 [0,6,40,60]
  | 139 => row 0 0 5 49 654 4 false 10 [0,5,40,56,60]
  | 140 => row 0 0 5 49 654 4 false 10 [0,6,40,44,54,65]
  | 141 => row 0 0 5 49 655 4 false 10 [0,4,40]
  | 142 => row 0 0 5 49 655 4 false 10 [0,5,6,10,40,41,44,54,64]
  | 143 => row 0 0 5 49 655 4 false 10 [0,6,40,44,54,65]
  | 144 => row 0 0 5 50 660 4 false 10 [0,4,40]
  | 145 => row 0 0 5 50 661 4 false 10 [0,4,40]
  | 146 => row 0 0 5 50 662 4 false 10 [0,4,40,46,50,65]
  | 147 => row 0 0 5 50 662 4 false 10 [0,4,14,40,46,51,65]
  | 148 => row 0 0 5 50 662 4 false 10 [0,4,40,46,54,65]
  | 149 => row 0 0 5 50 662 4 false 10 [0,4,10,40,47,71]
  | 150 => row 0 0 5 50 665 4 false 10 [0,4,6,40,50,65]
  | 151 => row 0 0 5 50 665 4 false 10 [0,4,6,40,54,65]
  | 152 => row 0 0 5 50 665 4 false 10 [0,6,40,44,54,65]
  | 153 => row 0 0 5 50 665 4 false 10 [0,4,7,40,70]
  | 154 => row 0 0 5 50 666 4 false 10 [0,4,7,10,40,71]
  | 155 => row 0 0 5 50 666 4 false 10 [0,4,7,40,64,76]
  | 156 => row 0 0 5 50 666 4 false 10 [0,4,7,40,70,77]
  | 157 => row 0 0 5 50 667 4 false 10 [0,4,7,40,70,77]
  | 158 => row 0 0 5 50 670 4 false 10 [0,4,10,40,41]
  | 159 => row 0 0 5 50 670 4 false 10 [0,5,10,40,41,44,54]
  | _ => row 0 0 5 50 670 4 false 10 [0,5,10,40,41,44,54]

private def stateAt_160 (i : ℕ) : State :=
match i with
  | 160 => row 0 0 5 50 670 4 false 10 [0,6,10,41,60]
  | 161 => row 0 0 5 50 670 4 false 10 [0,5,10,41,56,60]
  | 162 => row 0 0 5 50 670 4 false 10 [0,6,10,40,41,44,54,65]
  | 163 => row 0 0 5 50 671 4 false 10 [0,4,10,40,41]
  | 164 => row 0 0 5 50 671 4 false 10 [0,5,10,40,41,44,54]
  | 165 => row 0 0 5 50 671 4 false 10 [0,6,10,41,60]
  | 166 => row 0 0 5 50 671 4 false 10 [0,5,10,41,56,60]
  | 167 => row 0 0 6 54 719 4 false 10 [0,40,44]
  | 168 => row 0 0 6 54 720 4 false 10 [0,4,40,44]
  | 169 => row 0 0 6 54 720 4 false 10 [0,6,40,44,54,65]
  | 170 => row 0 0 6 54 721 4 false 10 [0,4,10,40,41,44]
  | 171 => row 0 0 6 54 721 4 false 10 [0,5,10,40,41,44,54]
  | 172 => row 0 0 6 54 721 4 false 10 [0,6,10,41,44,60]
  | 173 => row 0 0 6 54 721 4 false 10 [0,5,10,41,44,56,60]
  | 174 => row 0 0 6 54 721 4 false 10 [0,6,10,40,41,44,54,65]
  | 175 => row 0 0 6 54 721 4 false 10 [0,4,7,10,40,44,71]
  | 176 => row 0 0 6 57 752 4 false 10 [0,4,40,46,60]
  | 177 => row 0 0 6 57 752 4 false 10 [0,5,40,44,46,54,60]
  | 178 => row 0 0 6 57 753 4 false 10 [0,4,5,40,46,54,60]
  | 179 => row 0 0 6 57 753 4 false 10 [0,5,40,44,46,54,60]
  | 180 => row 0 0 6 57 754 4 false 10 [0,4,10,40,46,61]
  | 181 => row 0 0 6 57 754 4 false 10 [0,5,10,40,44,46,54,61]
  | 182 => row 0 0 6 57 759 4 false 10 [0,4,40,46,64]
  | 183 => row 0 0 6 57 759 4 false 10 [0,40,44,46,64]
  | 184 => row 0 0 6 57 760 4 false 10 [0,4,40,46,50,65]
  | 185 => row 0 0 6 57 760 4 false 10 [0,4,14,40,46,51,65]
  | 186 => row 0 0 6 57 760 4 false 10 [0,5,40,44,46,50,54,65]
  | 187 => row 0 0 6 57 761 4 false 10 [0,4,40,46,54,65]
  | 188 => row 0 0 6 57 761 4 false 10 [0,40,44,46,54,65]
  | 189 => row 0 0 6 58 770 4 false 10 [0,4,10,40,47,71]
  | 190 => row 0 0 6 61 811 4 false 10 [0,49,60,96]
  | 191 => row 0 0 6 61 816 4 true 10 [0,19,49,60,91,96,99]
  | _ => row 0 0 6 61 816 4 true 10 [0,19,49,60,91,96,99]

private def stateAt_192 (i : ℕ) : State :=
match i with
  | 192 => row 0 0 6 61 817 4 true 10 [0,19,49,60,91,96,99]
  | 193 => row 0 0 7 62 818 5 false 10 [0,4,40,50]
  | 194 => row 0 0 7 62 818 5 false 10 [0,5,40,44,50,54]
  | 195 => row 0 0 7 62 818 5 false 10 [0,6,50,60]
  | 196 => row 0 0 7 62 818 5 false 10 [0,5,50,56,60]
  | 197 => row 0 0 7 62 818 5 false 10 [0,6,40,44,50,54,65]
  | 198 => row 0 0 7 62 818 5 false 10 [0,4,49,50,60,96]
  | 199 => row 0 0 7 62 819 5 false 10 [0,4,6,40,50,64]
  | 200 => row 0 0 7 62 819 5 false 10 [0,5,6,10,40,41,44,50,54,64]
  | 201 => row 0 0 7 62 819 5 false 10 [0,4,6,40,50,65]
  | 202 => row 0 0 7 62 819 5 false 10 [0,6,40,44,50,54,65]
  | 203 => row 0 0 7 62 824 5 false 10 [0,4,40,50]
  | 204 => row 0 0 7 62 824 5 false 10 [0,4,6,10,41,50,60]
  | 205 => row 0 0 7 62 824 5 false 10 [0,4,5,10,41,50,56,60]
  | 206 => row 0 0 7 62 825 5 false 10 [0,4,40,44,50]
  | 207 => row 0 0 7 62 825 5 false 10 [0,4,10,40,46,50,61]
  | 208 => row 0 0 7 62 825 5 false 10 [0,4,40,46,50,64]
  | 209 => row 0 0 7 62 825 5 false 10 [0,4,40,46,50,65]
  | 210 => row 0 0 7 62 826 5 false 10 [0,4,5,40,50,54]
  | 211 => row 0 0 7 62 826 5 false 10 [0,5,40,44,50,54]
  | 212 => row 0 0 7 62 826 5 false 10 [0,5,6,10,41,50,54,60]
  | 213 => row 0 0 7 62 826 5 false 10 [0,5,10,41,50,54,56,60]
  | 214 => row 0 0 7 62 826 5 false 10 [0,4,49,50,60,96]
  | 215 => row 0 0 7 62 827 5 false 10 [0,6,50,60]
  | 216 => row 0 0 7 62 827 5 false 10 [0,5,50,56,60]
  | 217 => row 0 0 7 62 827 5 false 10 [0,4,6,10,40,50,61]
  | 218 => row 0 0 7 62 827 5 false 10 [0,5,6,10,40,44,50,54,61]
  | 219 => row 0 0 7 62 827 5 false 10 [0,4,5,10,40,50,56,61]
  | 220 => row 0 0 7 62 827 5 false 10 [0,5,10,40,44,50,54,56,61]
  | 221 => row 0 0 7 62 828 5 false 10 [0,4,6,40,50,64]
  | 222 => row 0 0 7 62 828 5 false 10 [0,5,6,10,40,41,44,50,54,64]
  | 223 => row 0 0 7 62 828 5 false 10 [0,4,6,40,50,65]
  | _ => row 0 0 7 62 828 5 false 10 [0,4,6,40,50,65]

private def stateAt_224 (i : ℕ) : State :=
match i with
  | 224 => row 0 0 7 62 828 5 false 10 [0,6,40,44,50,54,65]
  | 225 => row 0 0 7 63 840 5 false 10 [0,4,14,40,51]
  | 226 => row 0 0 7 66 883 5 false 10 [0,4,40,54]
  | 227 => row 0 0 7 66 883 5 false 10 [0,5,40,44,54]
  | 228 => row 0 0 7 66 883 5 false 10 [0,6,40,54,60]
  | 229 => row 0 0 7 66 883 5 false 10 [0,5,40,54,56,60]
  | 230 => row 0 0 7 66 883 5 false 10 [0,6,40,44,54,65]
  | 231 => row 0 0 7 67 884 5 false 10 [0,4,40,54]
  | 232 => row 0 0 7 67 884 5 false 10 [0,6,40,44,54,65]
  | 233 => row 0 0 7 67 885 5 false 10 [0,4,10,40,41,54]
  | 234 => row 0 0 7 67 885 5 false 10 [0,5,10,40,41,44,54]
  | 235 => row 0 0 7 67 885 5 false 10 [0,6,10,41,54,60]
  | 236 => row 0 0 7 67 885 5 false 10 [0,5,10,41,54,56,60]
  | 237 => row 0 0 7 67 885 5 false 10 [0,6,10,40,41,44,54,65]
  | 238 => row 0 0 7 67 889 5 false 10 [0,40,44,54]
  | 239 => row 0 0 7 67 890 5 false 10 [0,4,40,44,54]
  | 240 => row 0 0 7 67 890 5 false 10 [0,5,10,40,41,44,54]
  | 241 => row 0 0 7 67 890 5 false 10 [0,6,10,41,44,54,60]
  | 242 => row 0 0 7 67 890 5 false 10 [0,5,10,41,44,54,56,60]
  | 243 => row 0 0 7 67 890 5 false 10 [0,6,40,44,54,65]
  | 244 => row 0 0 7 67 893 5 false 10 [0,4,10,40,46,54,61]
  | 245 => row 0 0 7 67 893 5 false 10 [0,5,10,40,44,46,54,61]
  | 246 => row 0 0 7 67 893 5 false 10 [0,4,40,46,54,64]
  | 247 => row 0 0 7 67 893 5 false 10 [0,40,44,46,54,64]
  | 248 => row 0 0 7 67 894 5 false 10 [0,4,40,46,54,65]
  | 249 => row 0 0 7 67 894 5 false 10 [0,40,44,46,54,65]
  | 250 => row 0 0 7 69 916 5 false 10 [0,56,60]
  | 251 => row 0 0 7 69 917 5 false 10 [0,4,5,40,54,56,60]
  | 252 => row 0 0 7 69 917 5 false 10 [0,5,40,44,54,56,60]
  | 253 => row 0 0 7 69 917 5 false 10 [0,4,10,40,56,61]
  | 254 => row 0 0 7 69 917 5 false 10 [0,5,10,40,44,54,56,61]
  | 255 => row 0 0 8 72 958 5 true 10 [0,56,58,60,85]
  | _ => row 0 0 8 72 958 5 true 10 [0,56,58,60,85]

private def stateAt_256 (i : ℕ) : State :=
match i with
  | 256 => row 0 0 8 74 981 6 false 3 [0,60]
  | 257 => row 0 0 8 74 981 6 false 10 [0,4,40,60]
  | 258 => row 0 0 8 74 981 6 false 10 [0,5,40,44,54,60]
  | 259 => row 0 0 8 74 982 6 false 10 [0,4,5,40,54,60]
  | 260 => row 0 0 8 74 982 6 false 10 [0,5,40,44,54,60]
  | 261 => row 0 0 8 74 988 6 false 10 [0,4,40,60]
  | 262 => row 0 0 8 75 990 6 false 10 [0,4,5,40,54,60]
  | 263 => row 0 0 8 75 990 6 false 10 [0,5,40,44,54,60]
  | 264 => row 0 0 8 75 997 6 false 10 [0,4,10,40,61]
  | 265 => row 0 0 8 75 997 6 false 10 [0,5,10,40,44,54,61]
  | 266 => row 0 0 8 75 998 6 false 10 [0,4,10,40,61]
  | 267 => row 0 0 8 75 998 6 false 10 [0,5,10,40,44,54,61]
  | 268 => row 0 0 8 79 1047 6 false 10 [0,4,40,64]
  | 269 => row 0 0 8 79 1048 6 false 10 [0,4,10,40,41,64]
  | 270 => row 0 0 8 79 1048 6 false 10 [0,5,10,40,41,44,54,64]
  | 271 => row 0 0 9 79 1053 6 false 10 [0,40,44,64]
  | 272 => row 0 0 9 80 1063 6 false 10 [0,4,40,50,65]
  | 273 => row 0 0 9 80 1063 6 false 10 [0,5,40,44,50,54,65]
  | 274 => row 0 0 9 80 1064 6 false 10 [0,4,40,50,65]
  | 275 => row 0 0 9 80 1065 6 false 10 [0,4,14,40,51,65]
  | 276 => row 0 0 9 81 1069 6 false 10 [0,4,40,54,65]
  | 277 => row 0 0 9 81 1069 6 false 10 [0,5,40,44,54,65]
  | 278 => row 0 0 9 81 1070 6 false 10 [0,4,40,54,65]
  | 279 => row 0 0 9 81 1070 6 false 10 [0,40,44,54,65]
  | 280 => row 0 1 9 86 1145 7 false 10 [0,4,40,70]
  | 281 => row 0 1 9 86 1146 7 false 10 [0,4,7,40,70,77]
  | 282 => row 0 1 9 87 1156 7 false 10 [0,4,7,40,70]
  | 283 => row 0 1 9 87 1157 7 false 10 [0,4,7,40,70,77]
  | 284 => row 0 1 9 88 1161 7 false 10 [0,4,10,40,71]
  | 285 => row 0 1 9 88 1168 7 false 10 [0,4,14,40,71]
  | 286 => row 0 1 10 88 1168 7 false 10 [0,14,40,44,71]
  | 287 => row 0 1 10 94 1249 7 false 10 [0,4,40,64,76]
  | _ => row 0 1 10 94 1249 7 false 10 [0,4,40,64,76]

private def stateAt_288 (i : ℕ) : State :=
match i with
  | 288 => row 0 1 10 94 1250 7 false 10 [0,4,10,40,41,64,76]
  | 289 => row 0 1 10 95 1259 7 false 10 [0,4,40,70,77]
  | 290 => row 0 1 10 95 1260 7 false 10 [0,4,7,40,70,77]
  | 291 => row 0 1 10 95 1262 7 false 10 [0,4,14,40,71,77]
  | 292 => row 0 1 11 97 1292 7 true 10 [0,6,60,79,90]
  | 293 => row 0 1 11 97 1292 7 true 10 [0,7,60,79,89,90,96,98]
  | 294 => row 0 1 11 97 1292 7 true 10 [0,7,60,79,90,96,99]
  | 295 => row 0 1 11 98 1293 7 true 10 [0,7,60,79,89,90,96,98]
  | 296 => row 0 1 11 98 1293 7 true 10 [0,6,7,60,79,90,99]
  | 297 => row 0 1 11 98 1293 7 true 10 [0,7,60,79,90,96,99]
  | 298 => row 0 1 11 98 1294 7 true 10 [0,6,10,60,79,91]
  | 299 => row 0 1 11 98 1294 7 true 10 [0,7,10,60,79,89,91,96,98]
  | 300 => row 0 1 11 98 1294 7 true 10 [0,7,10,60,79,91,96,99]
  | 301 => row 0 1 11 98 1295 7 true 10 [0,18,60,79,89,91,96]
  | 302 => row 0 1 11 98 1305 7 true 10 [0,60,79,89,96,97,98]
  | 303 => row 0 1 11 98 1305 7 true 10 [0,6,60,79,90,97,99]
  | 304 => row 0 1 11 98 1305 7 true 10 [0,7,60,79,90,96,97,99]
  | 305 => row 0 1 11 98 1305 7 true 10 [0,19,60,79,91,96,97,99]
  | 306 => row 0 1 11 98 1305 7 true 10 [0,18,60,79,89,91,96,97,99]
  | 307 => row 0 1 11 98 1305 7 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 308 => row 0 1 11 99 1307 7 true 10 [0,60,79,89,96,98]
  | 309 => row 0 1 11 99 1307 7 true 10 [0,6,60,79,90,99]
  | 310 => row 0 1 11 99 1307 7 true 10 [0,7,60,79,90,96,99]
  | 311 => row 0 1 11 99 1307 7 true 10 [0,19,60,79,91,96,99]
  | 312 => row 0 1 11 99 1307 7 true 10 [0,18,60,79,89,91,96,99]
  | 313 => row 0 1 11 99 1307 7 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 314 => row 0 1 11 99 1308 7 true 10 [0,6,7,60,79,90,99]
  | 315 => row 0 1 11 99 1308 7 true 10 [0,60,79,96,99]
  | 316 => row 0 1 11 99 1308 7 true 10 [0,6,60,79,90,97,99]
  | 317 => row 0 1 11 99 1308 7 true 10 [0,6,10,60,79,91,97,99]
  | 318 => row 0 1 13 119 1570 9 false 10 [0,60,96]
  | 319 => row 0 1 13 121 1601 9 true 10 [0,6,10,60,79,91,97]
  | _ => row 0 1 13 121 1601 9 true 10 [0,6,10,60,79,91,97]

private def stateAt_320 (i : ℕ) : State :=
match i with
  | 320 => row 0 1 13 121 1601 9 true 10 [0,18,60,79,89,91,96,97]
  | 321 => row 0 1 13 121 1601 9 true 10 [0,7,60,79,89,90,96,97,98]
  | 322 => row 0 1 13 121 1601 9 true 10 [0,7,10,60,79,89,91,96,97,98]
  | 323 => row 0 1 13 121 1601 9 true 10 [0,6,7,60,79,90,97,99]
  | 324 => row 0 1 13 121 1601 9 true 10 [0,7,60,79,90,96,97,99]
  | 325 => row 0 1 13 121 1601 9 true 10 [0,7,10,60,79,91,96,97,99]
  | 326 => row 0 1 13 121 1602 9 true 10 [0,60,79,89,96,97,98]
  | 327 => row 0 1 13 121 1602 9 true 10 [0,6,60,79,90,97,99]
  | 328 => row 0 1 13 121 1602 9 true 10 [0,7,60,79,90,96,97,99]
  | 329 => row 0 1 13 121 1602 9 true 10 [0,19,60,79,91,96,97,99]
  | 330 => row 0 1 13 121 1602 9 true 10 [0,18,60,79,89,91,96,97,99]
  | 331 => row 0 1 13 121 1602 9 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 332 => row 0 1 13 121 1603 9 true 10 [0,60,79,89,96,97,98]
  | 333 => row 0 1 13 121 1603 9 true 10 [0,6,60,79,90,97,99]
  | 334 => row 0 1 13 121 1603 9 true 10 [0,7,60,79,90,96,97,99]
  | 335 => row 0 1 13 121 1603 9 true 10 [0,19,60,79,91,96,97,99]
  | 336 => row 0 1 13 121 1603 9 true 10 [0,18,60,79,89,91,96,97,99]
  | 337 => row 0 1 13 121 1603 9 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 338 => row 0 1 13 122 1618 9 true 10 [0,60,89,96,98]
  | 339 => row 0 1 13 122 1619 9 true 10 [0,60,89,96,98]
  | 340 => row 0 1 13 122 1619 9 true 10 [0,6,60,90,99]
  | 341 => row 0 1 13 122 1619 9 true 10 [0,5,56,60,90,99]
  | 342 => row 0 1 13 122 1619 9 true 10 [0,4,49,60,90,96,99]
  | 343 => row 0 1 13 122 1619 9 true 10 [0,7,60,79,90,96,99]
  | 344 => row 0 1 13 122 1619 9 true 10 [0,18,56,60,85,89,91,98,99]
  | 345 => row 0 1 13 122 1619 9 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 346 => row 0 1 13 122 1620 9 true 10 [0,6,7,60,79,90,99]
  | 347 => row 0 1 13 122 1620 9 true 10 [0,7,60,79,90,96,99]
  | 348 => row 0 1 13 122 1622 9 true 10 [0,18,56,60,85,91,99]
  | 349 => row 0 1 13 122 1622 9 true 10 [0,18,60,89,91,96,99]
  | 350 => row 0 1 13 123 1622 9 true 10 [0,19,60,91,96,99]
  | 351 => row 0 1 13 123 1629 9 true 10 [0,60,96,99]
  | _ => row 0 1 13 123 1629 9 true 10 [0,60,96,99]

private def stateAt_352 (i : ℕ) : State :=
match i with
  | 352 => row 0 1 13 123 1632 9 true 10 [0,6,60,79,90,97,99]
  | 353 => row 0 1 13 123 1632 9 true 10 [0,6,10,60,79,91,97,99]
  | 354 => row 0 1 13 123 1632 9 true 10 [0,7,60,79,90,96,97,99]
  | 355 => row 0 1 13 123 1632 9 true 10 [0,7,10,60,79,91,96,97,99]
  | 356 => row 0 1 13 123 1632 9 true 10 [0,19,60,79,91,96,97,99]
  | 357 => row 0 1 13 123 1632 9 true 10 [0,18,60,79,89,91,96,97,99]
  | 358 => row 0 1 13 123 1632 9 true 10 [0,60,79,89,96,97,98,99]
  | 359 => row 0 1 13 123 1634 9 true 10 [0,6,7,60,79,90,99]
  | 360 => row 0 1 13 123 1634 9 true 10 [0,18,56,60,85,91,99]
  | 361 => row 0 1 13 123 1634 9 true 10 [0,7,60,79,90,96,99]
  | 362 => row 0 1 13 123 1634 9 true 10 [0,19,60,91,96,99]
  | 363 => row 0 1 13 123 1634 9 true 10 [0,18,60,89,91,96,99]
  | 364 => row 0 1 13 123 1635 9 true 10 [0,6,7,60,79,90,99]
  | 365 => row 0 1 13 123 1635 9 true 10 [0,18,56,60,85,91,99]
  | 366 => row 0 1 13 123 1635 9 true 10 [0,7,60,79,90,96,99]
  | 367 => row 0 1 13 123 1635 9 true 10 [0,19,60,91,96,99]
  | 368 => row 0 1 13 123 1635 9 true 10 [0,18,60,89,91,96,99]
  | 369 => row 0 1 13 123 1635 9 true 10 [0,6,60,79,90,97,99]
  | 370 => row 0 1 13 123 1635 9 true 10 [0,6,10,60,79,91,97,99]
  | 371 => row 0 1 13 123 1635 9 true 10 [0,7,10,60,79,91,96,97,99]
  | 372 => row 0 1 13 123 1635 9 true 10 [0,60,79,89,96,97,98,99]
  | 373 => row 1 1 14 124 1636 0 false 5 [0]
  | 374 => row 1 1 14 124 1636 0 false 10 [0,4,40]
  | 375 => row 1 1 14 124 1636 0 false 10 [0,5,40,44,54]
  | 376 => row 1 1 14 124 1636 0 false 10 [0,6,60]
  | 377 => row 1 1 14 124 1636 0 false 10 [0,5,56,60]
  | 378 => row 1 1 14 124 1636 0 false 10 [0,6,40,44,54,65]
  | 379 => row 1 1 14 124 1636 0 false 10 [0,4,49,60,96]
  | 380 => row 1 1 14 124 1637 0 false 10 [0,4,6,40,64]
  | 381 => row 1 1 14 124 1637 0 false 10 [0,5,6,10,40,41,44,54,64]
  | 382 => row 1 1 14 124 1637 0 false 10 [0,4,6,40,50,65]
  | 383 => row 1 1 14 124 1637 0 false 10 [0,4,6,40,54,65]
  | _ => row 1 1 14 124 1637 0 false 10 [0,4,6,40,54,65]

private def stateAt_384 (i : ℕ) : State :=
match i with
  | 384 => row 1 1 14 124 1637 0 false 10 [0,6,40,44,54,65]
  | 385 => row 1 1 14 124 1637 0 false 10 [0,4,7,40,70]
  | 386 => row 1 1 14 124 1637 0 false 10 [0,4,7,10,40,71]
  | 387 => row 1 1 14 124 1642 0 false 10 [0,4,40]
  | 388 => row 1 1 14 124 1642 0 false 10 [0,4,6,10,41,60]
  | 389 => row 1 1 14 124 1642 0 false 10 [0,4,5,10,41,56,60]
  | 390 => row 1 1 14 124 1643 0 false 10 [0,4,40,44]
  | 391 => row 1 1 14 124 1643 0 false 10 [0,4,10,40,46,61]
  | 392 => row 1 1 14 124 1643 0 false 10 [0,4,40,46,64]
  | 393 => row 1 1 14 124 1643 0 false 10 [0,4,40,46,50,65]
  | 394 => row 1 1 14 124 1643 0 false 10 [0,4,14,40,46,51,65]
  | 395 => row 1 1 14 124 1643 0 false 10 [0,4,40,46,54,65]
  | 396 => row 1 1 14 124 1643 0 false 10 [0,4,10,40,47,71]
  | 397 => row 1 1 14 124 1644 0 false 10 [0,4,5,40,54]
  | 398 => row 1 1 14 124 1644 0 false 10 [0,5,40,44,54]
  | 399 => row 1 1 14 124 1644 0 false 10 [0,5,6,10,41,54,60]
  | 400 => row 1 1 14 124 1644 0 false 10 [0,5,10,41,54,56,60]
  | 401 => row 1 1 14 124 1644 0 false 10 [0,4,49,60,96]
  | 402 => row 1 1 14 124 1645 0 false 10 [0,6,60]
  | 403 => row 1 1 14 124 1645 0 false 10 [0,5,56,60]
  | 404 => row 1 1 14 124 1645 0 false 10 [0,4,6,10,40,61]
  | 405 => row 1 1 14 124 1645 0 false 10 [0,5,6,10,40,44,54,61]
  | 406 => row 1 1 14 124 1645 0 false 10 [0,4,5,10,40,56,61]
  | 407 => row 1 1 14 124 1645 0 false 10 [0,5,10,40,44,54,56,61]
  | 408 => row 1 1 14 124 1646 0 false 10 [0,4,6,40,64]
  | 409 => row 1 1 14 124 1646 0 false 10 [0,5,6,10,40,41,44,54,64]
  | 410 => row 1 1 14 124 1646 0 false 10 [0,4,6,40,50,65]
  | 411 => row 1 1 14 124 1646 0 false 10 [0,4,6,40,54,65]
  | 412 => row 1 1 14 124 1646 0 false 10 [0,6,40,44,54,65]
  | 413 => row 1 1 14 124 1647 0 false 10 [0,4,7,40,70]
  | 414 => row 1 1 14 124 1647 0 false 10 [0,4,7,10,40,71]
  | 415 => row 1 1 14 124 1648 0 false 10 [0,4,7,40,64,76]
  | _ => row 1 1 14 124 1648 0 false 10 [0,4,7,40,64,76]

private def stateAt_416 (i : ℕ) : State :=
match i with
  | 416 => row 1 1 14 124 1648 0 false 10 [0,4,7,40,70,77]
  | 417 => row 1 1 14 124 1648 0 true 10 [0,6,7,10,60,79,91]
  | 418 => row 1 1 14 124 1648 0 true 10 [0,7,10,60,79,89,91,96,98]
  | 419 => row 1 1 14 124 1648 0 true 10 [0,7,10,60,79,91,96,99]
  | 420 => row 1 1 14 124 1649 0 true 10 [0,7,60,79,89,96,98]
  | 421 => row 1 1 14 124 1649 0 true 10 [0,6,7,60,79,90,99]
  | 422 => row 1 1 14 124 1649 0 true 10 [0,7,60,79,96,99]
  | 423 => row 1 1 14 124 1649 0 true 10 [0,6,7,10,60,79,91,97,99]
  | 424 => row 1 1 14 128 1701 0 false 10 [0,4,40]
  | 425 => row 1 1 14 129 1702 0 false 10 [0,4,40]
  | 426 => row 1 1 14 129 1703 0 false 10 [0,4,10,40,41]
  | 427 => row 1 1 14 129 1703 0 false 10 [0,4,6,10,41,60]
  | 428 => row 1 1 14 129 1703 0 false 10 [0,4,5,10,41,56,60]
  | 429 => row 1 1 14 129 1707 0 false 10 [0,4,40,44]
  | 430 => row 1 1 14 129 1708 0 false 10 [0,4,40,44]
  | 431 => row 1 1 14 129 1708 0 false 10 [0,4,6,10,41,44,60]
  | 432 => row 1 1 14 129 1708 0 false 10 [0,4,5,10,41,44,56,60]
  | 433 => row 1 1 14 129 1711 0 false 10 [0,4,10,40,46,61]
  | 434 => row 1 1 14 129 1711 0 false 10 [0,4,40,46,64]
  | 435 => row 1 1 14 129 1712 0 false 10 [0,4,40,46,50,65]
  | 436 => row 1 1 14 129 1712 0 false 10 [0,4,14,40,46,51,65]
  | 437 => row 1 1 14 129 1712 0 false 10 [0,4,40,46,54,65]
  | 438 => row 1 1 14 129 1713 0 false 10 [0,4,10,40,47,71]
  | 439 => row 1 1 14 130 1717 0 false 10 [0,4,49,60,96]
  | 440 => row 1 1 14 130 1724 0 false 10 [0,4,5,40,54]
  | 441 => row 1 1 14 130 1724 0 false 10 [0,5,40,44,54]
  | 442 => row 1 1 14 130 1724 0 false 10 [0,5,6,10,41,54,60]
  | 443 => row 1 1 14 130 1724 0 false 10 [0,5,10,41,54,56,60]
  | 444 => row 1 1 14 130 1725 0 false 10 [0,4,5,40,44,54]
  | 445 => row 1 1 14 130 1725 0 false 10 [0,5,10,40,41,44,54]
  | 446 => row 1 1 14 130 1725 0 false 10 [0,5,6,10,41,44,54,60]
  | 447 => row 1 1 14 130 1725 0 false 10 [0,5,10,41,44,54,56,60]
  | _ => row 1 1 14 130 1725 0 false 10 [0,5,10,41,44,54,56,60]

private def stateAt_448 (i : ℕ) : State :=
match i with
  | 448 => row 1 1 14 130 1725 0 false 10 [0,5,6,40,44,54,65]
  | 449 => row 1 1 14 130 1725 0 false 10 [0,4,5,40,46,54,65]
  | 450 => row 1 1 14 130 1725 0 false 10 [0,5,40,44,46,54,65]
  | 451 => row 1 1 14 130 1727 0 false 10 [0,5,56,60]
  | 452 => row 1 1 14 130 1727 0 false 10 [0,4,5,10,40,56,61]
  | 453 => row 1 1 14 130 1727 0 false 10 [0,5,10,40,44,54,56,61]
  | 454 => row 1 1 14 131 1734 0 false 10 [0,6,60]
  | 455 => row 1 1 14 131 1735 0 false 10 [0,4,5,6,40,54,60]
  | 456 => row 1 1 14 131 1735 0 false 10 [0,5,6,40,44,54,60]
  | 457 => row 1 1 14 131 1735 0 false 10 [0,4,6,10,40,61]
  | 458 => row 1 1 14 131 1735 0 false 10 [0,5,6,10,40,44,54,61]
  | 459 => row 1 1 14 131 1740 0 false 10 [0,4,6,40,64]
  | 460 => row 1 1 14 131 1740 0 false 10 [0,5,6,10,40,41,44,54,64]
  | 461 => row 1 1 14 132 1742 0 false 10 [0,4,6,40,50,65]
  | 462 => row 1 1 14 132 1742 0 false 10 [0,4,6,40,54,65]
  | 463 => row 1 1 14 132 1742 0 false 10 [0,5,6,40,44,54,65]
  | 464 => row 1 1 14 132 1743 0 false 10 [0,4,6,40,54,65]
  | 465 => row 1 1 14 132 1743 0 false 10 [0,6,40,44,54,65]
  | 466 => row 1 1 14 132 1750 0 false 10 [0,4,7,40,70]
  | 467 => row 1 1 14 132 1751 0 false 10 [0,4,7,40,70]
  | 468 => row 1 1 14 132 1752 0 false 10 [0,4,7,10,40,71]
  | 469 => row 1 1 15 133 1760 0 false 10 [0,4,7,40,64,76]
  | 470 => row 1 1 15 133 1761 0 false 10 [0,4,7,10,40,41,64,76]
  | 471 => row 1 1 15 133 1761 0 false 10 [0,4,7,40,70,77]
  | 472 => row 1 1 15 133 1762 0 false 10 [0,4,7,40,70,77]
  | 473 => row 1 1 15 133 1765 0 true 10 [0,6,7,10,60,79,91]
  | 474 => row 1 1 15 133 1765 0 true 10 [0,7,10,60,79,89,91,96,98]
  | 475 => row 1 1 15 133 1765 0 true 10 [0,7,10,60,79,91,96,99]
  | 476 => row 1 1 15 133 1766 0 true 10 [0,7,60,79,89,96,98]
  | 477 => row 1 1 15 133 1766 0 true 10 [0,6,7,60,79,90,99]
  | 478 => row 1 1 15 133 1766 0 true 10 [0,7,60,79,96,99]
  | 479 => row 1 1 15 133 1766 0 true 10 [0,6,7,10,60,79,91,97,99]
  | _ => row 1 1 15 133 1766 0 true 10 [0,6,7,10,60,79,91,97,99]

private def stateAt_480 (i : ℕ) : State :=
match i with
  | 480 => row 1 1 15 136 1799 1 false 10 [0,4,10,40]
  | 481 => row 1 1 15 136 1799 1 false 10 [0,5,10,40,44,54]
  | 482 => row 1 1 15 136 1799 1 false 10 [0,6,10,60]
  | 483 => row 1 1 15 136 1799 1 false 10 [0,5,10,56,60]
  | 484 => row 1 1 15 136 1799 1 false 10 [0,6,10,40,44,54,65]
  | 485 => row 1 1 15 136 1799 1 false 10 [0,4,10,49,60,96]
  | 486 => row 1 1 15 136 1800 1 false 10 [0,4,5,10,40,54]
  | 487 => row 1 1 15 136 1800 1 false 10 [0,5,10,40,44,54]
  | 488 => row 1 1 15 136 1800 1 false 10 [0,6,10,60]
  | 489 => row 1 1 15 136 1800 1 false 10 [0,5,10,56,60]
  | 490 => row 1 1 15 136 1800 1 false 10 [0,4,6,10,40,64]
  | 491 => row 1 1 15 136 1800 1 false 10 [0,4,6,10,40,50,65]
  | 492 => row 1 1 15 136 1800 1 false 10 [0,4,6,10,40,54,65]
  | 493 => row 1 1 15 136 1800 1 false 10 [0,6,10,40,44,54,65]
  | 494 => row 1 1 15 136 1800 1 false 10 [0,4,7,10,40,70]
  | 495 => row 1 1 15 136 1800 1 false 10 [0,4,7,10,40,64,76]
  | 496 => row 1 1 15 136 1800 1 false 10 [0,4,10,49,60,96]
  | 497 => row 1 1 15 136 1800 1 true 10 [0,7,10,60,79,89,96,98]
  | 498 => row 1 1 15 136 1800 1 true 10 [0,6,7,10,60,79,90,99]
  | 499 => row 1 1 15 136 1800 1 true 10 [0,7,10,60,79,96,99]
  | 500 => row 1 1 15 136 1806 1 false 10 [0,4,10,40]
  | 501 => row 1 1 15 136 1807 1 false 10 [0,4,10,40,46,64]
  | 502 => row 1 1 15 137 1807 1 false 10 [0,4,10,49,60,96]
  | 503 => row 1 1 15 137 1808 1 false 10 [0,4,5,10,40,54]
  | 504 => row 1 1 15 137 1808 1 false 10 [0,5,10,40,44,54]
  | 505 => row 1 1 15 137 1808 1 false 10 [0,5,10,56,60]
  | 506 => row 1 1 15 137 1809 1 false 10 [0,6,10,60]
  | 507 => row 1 1 15 137 1810 1 false 10 [0,4,6,10,40,64]
  | 508 => row 1 1 15 141 1865 1 false 10 [0,4,14,40]
  | 509 => row 1 1 16 141 1871 1 false 10 [0,14,40,44]
  | 510 => row 1 1 16 142 1874 1 false 10 [0,4,14,40,46,60]
  | 511 => row 1 1 16 142 1874 1 false 10 [0,5,14,40,44,46,54,60]
  | _ => row 1 1 16 142 1874 1 false 10 [0,5,14,40,44,46,54,60]

private def stateAt_512 (i : ℕ) : State :=
match i with
  | 512 => row 1 1 16 142 1875 1 false 10 [0,4,14,40,46,64]
  | 513 => row 1 1 16 142 1875 1 false 10 [0,14,40,44,46,64]
  | 514 => row 1 1 16 142 1875 1 false 10 [0,4,14,40,46,50,65]
  | 515 => row 1 1 16 142 1875 1 false 10 [0,4,14,40,46,54,65]
  | 516 => row 1 1 16 142 1875 1 false 10 [0,14,40,44,46,54,65]
  | 517 => row 1 1 16 147 1939 1 true 10 [0,18,56,60,85]
  | 518 => row 1 1 16 147 1940 1 true 10 [0,18,56,58,60,85]
  | 519 => row 1 1 16 147 1946 1 true 10 [0,18,60,89,96]
  | 520 => row 1 1 16 148 1959 1 true 10 [0,19,60,79,89,96,97,98]
  | 521 => row 1 1 16 148 1961 1 true 10 [0,19,60,89,96,98]
  | 522 => row 1 1 16 148 1962 1 true 10 [0,19,60,96,99]
  | 523 => row 1 1 16 148 1963 1 true 10 [0,19,60,79,89,96,97,98,99]
  | 524 => row 1 2 19 173 2290 4 false 7 [0,40]
  | 525 => row 1 2 19 173 2290 4 false 10 [0,4,40]
  | 526 => row 1 2 19 173 2290 4 false 10 [0,5,40,44,54]
  | 527 => row 1 2 19 173 2290 4 false 10 [0,6,40,60]
  | 528 => row 1 2 19 173 2290 4 false 10 [0,5,40,56,60]
  | 529 => row 1 2 19 173 2290 4 false 10 [0,6,40,44,54,65]
  | 530 => row 1 2 19 173 2291 4 false 10 [0,4,40]
  | 531 => row 1 2 19 173 2291 4 false 10 [0,5,6,10,40,41,44,54,64]
  | 532 => row 1 2 19 173 2291 4 false 10 [0,6,40,44,54,65]
  | 533 => row 1 2 19 174 2296 4 false 10 [0,4,40]
  | 534 => row 1 2 19 174 2297 4 false 10 [0,4,40]
  | 535 => row 1 2 19 174 2298 4 false 10 [0,4,40,46,50,65]
  | 536 => row 1 2 19 174 2298 4 false 10 [0,4,14,40,46,51,65]
  | 537 => row 1 2 19 174 2298 4 false 10 [0,4,40,46,54,65]
  | 538 => row 1 2 19 174 2298 4 false 10 [0,4,10,40,47,71]
  | 539 => row 1 2 19 174 2301 4 false 10 [0,4,6,40,50,65]
  | 540 => row 1 2 19 174 2301 4 false 10 [0,4,6,40,54,65]
  | 541 => row 1 2 19 174 2301 4 false 10 [0,6,40,44,54,65]
  | 542 => row 1 2 19 174 2301 4 false 10 [0,4,7,40,70]
  | 543 => row 1 2 19 174 2302 4 false 10 [0,4,7,10,40,71]
  | _ => row 1 2 19 174 2302 4 false 10 [0,4,7,10,40,71]

private def stateAt_544 (i : ℕ) : State :=
match i with
  | 544 => row 1 2 19 174 2302 4 false 10 [0,4,7,40,64,76]
  | 545 => row 1 2 19 174 2302 4 false 10 [0,4,7,40,70,77]
  | 546 => row 1 2 19 174 2303 4 false 10 [0,4,7,40,70,77]
  | 547 => row 1 2 19 174 2306 4 false 10 [0,4,10,40,41]
  | 548 => row 1 2 19 174 2306 4 false 10 [0,5,10,40,41,44,54]
  | 549 => row 1 2 19 174 2306 4 false 10 [0,6,10,41,60]
  | 550 => row 1 2 19 174 2306 4 false 10 [0,5,10,41,56,60]
  | 551 => row 1 2 19 174 2306 4 false 10 [0,6,10,40,41,44,54,65]
  | 552 => row 1 2 19 174 2307 4 false 10 [0,4,10,40,41]
  | 553 => row 1 2 19 174 2307 4 false 10 [0,5,10,40,41,44,54]
  | 554 => row 1 2 19 174 2307 4 false 10 [0,6,10,41,60]
  | 555 => row 1 2 19 174 2307 4 false 10 [0,5,10,41,56,60]
  | 556 => row 1 2 20 178 2355 4 false 10 [0,40,44]
  | 557 => row 1 2 20 178 2356 4 false 10 [0,4,40,44]
  | 558 => row 1 2 20 178 2356 4 false 10 [0,6,40,44,54,65]
  | 559 => row 1 2 20 178 2357 4 false 10 [0,4,10,40,41,44]
  | 560 => row 1 2 20 178 2357 4 false 10 [0,5,10,40,41,44,54]
  | 561 => row 1 2 20 178 2357 4 false 10 [0,6,10,41,44,60]
  | 562 => row 1 2 20 178 2357 4 false 10 [0,5,10,41,44,56,60]
  | 563 => row 1 2 20 178 2357 4 false 10 [0,6,10,40,41,44,54,65]
  | 564 => row 1 2 20 178 2357 4 false 10 [0,4,7,10,40,44,71]
  | 565 => row 1 2 20 181 2388 4 false 10 [0,4,40,46,60]
  | 566 => row 1 2 20 181 2388 4 false 10 [0,5,40,44,46,54,60]
  | 567 => row 1 2 20 181 2389 4 false 10 [0,4,5,40,46,54,60]
  | 568 => row 1 2 20 181 2389 4 false 10 [0,5,40,44,46,54,60]
  | 569 => row 1 2 20 181 2390 4 false 10 [0,4,10,40,46,61]
  | 570 => row 1 2 20 181 2390 4 false 10 [0,5,10,40,44,46,54,61]
  | 571 => row 1 2 20 181 2395 4 false 10 [0,4,40,46,64]
  | 572 => row 1 2 20 181 2395 4 false 10 [0,40,44,46,64]
  | 573 => row 1 2 20 181 2396 4 false 10 [0,4,40,46,50,65]
  | 574 => row 1 2 20 181 2396 4 false 10 [0,4,14,40,46,51,65]
  | 575 => row 1 2 20 181 2396 4 false 10 [0,5,40,44,46,50,54,65]
  | _ => row 1 2 20 181 2396 4 false 10 [0,5,40,44,46,50,54,65]

private def stateAt_576 (i : ℕ) : State :=
match i with
  | 576 => row 1 2 20 181 2397 4 false 10 [0,4,40,46,54,65]
  | 577 => row 1 2 20 181 2397 4 false 10 [0,40,44,46,54,65]
  | 578 => row 1 2 22 198 2617 6 false 8 [0,60]
  | 579 => row 1 2 22 198 2617 6 false 10 [0,4,40,60]
  | 580 => row 1 2 22 198 2617 6 false 10 [0,5,40,44,54,60]
  | 581 => row 1 2 22 198 2618 6 false 10 [0,4,5,40,54,60]
  | 582 => row 1 2 22 198 2618 6 false 10 [0,5,40,44,54,60]
  | 583 => row 1 2 22 198 2624 6 false 10 [0,4,40,60]
  | 584 => row 1 2 22 199 2626 6 false 10 [0,4,5,40,54,60]
  | 585 => row 1 2 22 199 2626 6 false 10 [0,5,40,44,54,60]
  | 586 => row 1 2 22 199 2633 6 false 10 [0,4,10,40,61]
  | 587 => row 1 2 22 199 2633 6 false 10 [0,5,10,40,44,54,61]
  | 588 => row 1 2 22 199 2634 6 false 10 [0,4,10,40,61]
  | 589 => row 1 2 22 199 2634 6 false 10 [0,5,10,40,44,54,61]
  | 590 => row 1 2 22 203 2683 6 false 10 [0,4,40,64]
  | 591 => row 1 2 22 203 2684 6 false 10 [0,4,10,40,41,64]
  | 592 => row 1 2 22 203 2684 6 false 10 [0,5,10,40,41,44,54,64]
  | 593 => row 1 2 23 203 2689 6 false 10 [0,40,44,64]
  | 594 => row 1 2 23 204 2699 6 false 10 [0,4,40,50,65]
  | 595 => row 1 2 23 204 2699 6 false 10 [0,5,40,44,50,54,65]
  | 596 => row 1 2 23 204 2700 6 false 10 [0,4,40,50,65]
  | 597 => row 1 2 23 204 2701 6 false 10 [0,4,14,40,51,65]
  | 598 => row 1 2 23 205 2705 6 false 10 [0,4,40,54,65]
  | 599 => row 1 2 23 205 2705 6 false 10 [0,5,40,44,54,65]
  | 600 => row 1 2 23 205 2706 6 false 10 [0,4,40,54,65]
  | 601 => row 1 2 23 205 2706 6 false 10 [0,40,44,54,65]
  | 602 => row 1 2 23 210 2781 7 false 10 [0,4,40,70]
  | 603 => row 1 2 23 210 2782 7 false 10 [0,4,7,40,70,77]
  | 604 => row 1 2 23 211 2792 7 false 10 [0,4,7,40,70]
  | 605 => row 1 2 23 211 2793 7 false 10 [0,4,7,40,70,77]
  | 606 => row 1 2 23 212 2797 7 false 10 [0,4,10,40,71]
  | 607 => row 1 2 23 212 2804 7 false 10 [0,4,14,40,71]
  | _ => row 1 2 23 212 2804 7 false 10 [0,4,14,40,71]

private def stateAt_608 (i : ℕ) : State :=
match i with
  | 608 => row 1 2 24 212 2804 7 false 10 [0,14,40,44,71]
  | 609 => row 1 2 24 218 2885 7 false 10 [0,4,40,64,76]
  | 610 => row 1 2 24 218 2886 7 false 10 [0,4,10,40,41,64,76]
  | 611 => row 1 2 24 219 2895 7 false 10 [0,4,40,70,77]
  | 612 => row 1 2 24 219 2896 7 false 10 [0,4,7,40,70,77]
  | 613 => row 1 2 24 219 2898 7 false 10 [0,4,14,40,71,77]
  | 614 => row 1 2 25 221 2928 7 true 10 [0,6,60,79,90]
  | 615 => row 1 2 25 221 2928 7 true 10 [0,7,60,79,89,90,96,98]
  | 616 => row 1 2 25 221 2928 7 true 10 [0,7,60,79,90,96,99]
  | 617 => row 1 2 25 222 2929 7 true 10 [0,7,60,79,89,90,96,98]
  | 618 => row 1 2 25 222 2929 7 true 10 [0,6,7,60,79,90,99]
  | 619 => row 1 2 25 222 2929 7 true 10 [0,7,60,79,90,96,99]
  | 620 => row 1 2 25 222 2930 7 true 10 [0,6,10,60,79,91]
  | 621 => row 1 2 25 222 2930 7 true 10 [0,7,10,60,79,89,91,96,98]
  | 622 => row 1 2 25 222 2930 7 true 10 [0,7,10,60,79,91,96,99]
  | 623 => row 1 2 25 222 2931 7 true 10 [0,18,60,79,89,91,96]
  | 624 => row 1 2 25 222 2941 7 true 10 [0,60,79,89,96,97,98]
  | 625 => row 1 2 25 222 2941 7 true 10 [0,6,60,79,90,97,99]
  | 626 => row 1 2 25 222 2941 7 true 10 [0,7,60,79,90,96,97,99]
  | 627 => row 1 2 25 222 2941 7 true 10 [0,19,60,79,91,96,97,99]
  | 628 => row 1 2 25 222 2941 7 true 10 [0,18,60,79,89,91,96,97,99]
  | 629 => row 1 2 25 222 2941 7 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 630 => row 1 2 25 223 2943 7 true 10 [0,60,79,89,96,98]
  | 631 => row 1 2 25 223 2943 7 true 10 [0,6,60,79,90,99]
  | 632 => row 1 2 25 223 2943 7 true 10 [0,7,60,79,90,96,99]
  | 633 => row 1 2 25 223 2943 7 true 10 [0,19,60,79,91,96,99]
  | 634 => row 1 2 25 223 2943 7 true 10 [0,18,60,79,89,91,96,99]
  | 635 => row 1 2 25 223 2943 7 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 636 => row 1 2 25 223 2944 7 true 10 [0,6,7,60,79,90,99]
  | 637 => row 1 2 25 223 2944 7 true 10 [0,60,79,96,99]
  | 638 => row 1 2 25 223 2944 7 true 10 [0,6,60,79,90,97,99]
  | 639 => row 1 2 25 223 2944 7 true 10 [0,6,10,60,79,91,97,99]
  | _ => row 1 2 25 223 2944 7 true 10 [0,6,10,60,79,91,97,99]

private def stateAt_640 (i : ℕ) : State :=
match i with
  | 640 => row 1 2 25 230 3036 8 true 10 [0,56,60,85]
  | 641 => row 1 2 26 230 3040 8 true 10 [0,56,58,60,85]
  | 642 => row 1 2 26 230 3042 8 true 10 [0,60,86]
  | 643 => row 1 2 26 235 3101 8 true 10 [0,60,89,96]
  | 644 => row 1 2 26 235 3106 8 true 10 [0,60,89,96,98]
  | 645 => row 1 2 26 235 3106 8 true 10 [0,6,60,89,90,99]
  | 646 => row 1 2 26 235 3106 8 true 10 [0,5,56,60,89,90,99]
  | 647 => row 1 2 26 235 3106 8 true 10 [0,7,60,79,89,90,96,99]
  | 648 => row 1 2 26 235 3106 8 true 10 [0,18,56,60,85,89,91,98,99]
  | 649 => row 1 2 26 235 3106 8 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 650 => row 1 2 26 235 3107 8 true 10 [0,18,56,60,85,89,91,99]
  | 651 => row 1 2 26 235 3107 8 true 10 [0,60,89,96,99]
  | 652 => row 1 2 26 235 3108 8 true 10 [0,6,60,79,89,90,97,99]
  | 653 => row 1 2 26 235 3108 8 true 10 [0,6,10,60,79,89,91,97,99]
  | 654 => row 1 2 26 235 3108 8 true 10 [0,7,60,79,89,90,96,97,99]
  | 655 => row 1 2 26 235 3108 8 true 10 [0,7,10,60,79,89,91,96,97,99]
  | 656 => row 1 2 26 235 3108 8 true 10 [0,18,60,79,89,91,96,97,99]
  | 657 => row 1 2 26 235 3108 8 true 10 [0,19,60,79,89,91,96,97,99]
  | 658 => row 1 2 26 235 3108 8 true 10 [0,60,79,89,96,97,98,99]
  | 659 => row 1 2 26 235 3108 9 true 10 [0,6,60,90]
  | 660 => row 1 2 26 235 3108 9 true 10 [0,5,56,60,90]
  | 661 => row 1 2 26 235 3108 9 true 10 [0,4,49,60,90,96]
  | 662 => row 1 2 26 235 3109 9 true 10 [0,6,7,10,60,79,90,91]
  | 663 => row 1 2 26 235 3109 9 true 10 [0,7,60,79,89,90,96,98]
  | 664 => row 1 2 26 235 3109 9 true 10 [0,6,7,60,79,90,99]
  | 665 => row 1 2 26 235 3109 9 true 10 [0,7,60,79,90,96,99]
  | 666 => row 1 2 26 236 3121 9 true 10 [0,7,60,79,89,90,96,98]
  | 667 => row 1 2 26 236 3121 9 true 10 [0,6,7,60,79,90,99]
  | 668 => row 1 2 26 236 3121 9 true 10 [0,7,60,79,90,96,99]
  | 669 => row 1 2 26 236 3124 9 true 10 [0,6,10,60,91]
  | 670 => row 1 2 26 236 3124 9 true 10 [0,5,10,56,60,91]
  | 671 => row 1 2 26 236 3124 9 true 10 [0,4,10,49,60,91,96]
  | _ => row 1 2 26 236 3124 9 true 10 [0,4,10,49,60,91,96]

private def stateAt_672 (i : ℕ) : State :=
match i with
  | 672 => row 1 2 26 236 3124 9 true 10 [0,7,10,60,79,89,91,96,98]
  | 673 => row 1 2 26 236 3124 9 true 10 [0,7,10,60,79,91,96,99]
  | 674 => row 1 2 26 236 3125 9 true 10 [0,6,10,60,91]
  | 675 => row 1 2 26 236 3125 9 true 10 [0,5,10,56,60,91]
  | 676 => row 1 2 26 236 3125 9 true 10 [0,4,10,49,60,91,96]
  | 677 => row 1 2 26 237 3138 9 true 10 [0,18,56,60,85,91]
  | 678 => row 1 2 26 237 3139 9 true 10 [0,18,60,89,91,96]
  | 679 => row 1 2 26 238 3140 9 true 10 [0,19,60,89,91,96,98]
  | 680 => row 1 2 26 238 3141 9 true 10 [0,19,60,91,96,99]
  | 681 => row 1 2 27 243 3206 9 true 10 [0,60,96]
  | 682 => row 1 2 27 245 3237 9 true 10 [0,6,10,60,79,91,97]
  | 683 => row 1 2 27 245 3237 9 true 10 [0,18,60,79,89,91,96,97]
  | 684 => row 1 2 27 245 3237 9 true 10 [0,7,60,79,89,90,96,97,98]
  | 685 => row 1 2 27 245 3237 9 true 10 [0,7,10,60,79,89,91,96,97,98]
  | 686 => row 1 2 27 245 3237 9 true 10 [0,6,7,60,79,90,97,99]
  | 687 => row 1 2 27 245 3237 9 true 10 [0,7,60,79,90,96,97,99]
  | 688 => row 1 2 27 245 3237 9 true 10 [0,7,10,60,79,91,96,97,99]
  | 689 => row 1 2 27 245 3238 9 true 10 [0,60,79,89,96,97,98]
  | 690 => row 1 2 27 245 3238 9 true 10 [0,6,60,79,90,97,99]
  | 691 => row 1 2 27 245 3238 9 true 10 [0,7,60,79,90,96,97,99]
  | 692 => row 1 2 27 245 3238 9 true 10 [0,19,60,79,91,96,97,99]
  | 693 => row 1 2 27 245 3238 9 true 10 [0,18,60,79,89,91,96,97,99]
  | 694 => row 1 2 27 245 3238 9 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 695 => row 1 2 27 245 3239 9 true 10 [0,60,79,89,96,97,98]
  | 696 => row 1 2 27 245 3239 9 true 10 [0,6,60,79,90,97,99]
  | 697 => row 1 2 27 245 3239 9 true 10 [0,7,60,79,90,96,97,99]
  | 698 => row 1 2 27 245 3239 9 true 10 [0,19,60,79,91,96,97,99]
  | 699 => row 1 2 27 245 3239 9 true 10 [0,18,60,79,89,91,96,97,99]
  | 700 => row 1 2 27 245 3239 9 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 701 => row 1 2 27 246 3254 9 true 10 [0,60,89,96,98]
  | 702 => row 1 2 27 246 3255 9 true 10 [0,60,89,96,98]
  | 703 => row 1 2 27 246 3255 9 true 10 [0,6,60,90,99]
  | _ => row 1 2 27 246 3255 9 true 10 [0,6,60,90,99]

private def stateAt_704 (i : ℕ) : State :=
match i with
  | 704 => row 1 2 27 246 3255 9 true 10 [0,5,56,60,90,99]
  | 705 => row 1 2 27 246 3255 9 true 10 [0,4,49,60,90,96,99]
  | 706 => row 1 2 27 246 3255 9 true 10 [0,7,60,79,90,96,99]
  | 707 => row 1 2 27 246 3255 9 true 10 [0,18,56,60,85,89,91,98,99]
  | 708 => row 1 2 27 246 3255 9 true 10 [0,6,10,60,79,89,91,97,98,99]
  | 709 => row 1 2 27 246 3256 9 true 10 [0,6,7,60,79,90,99]
  | 710 => row 1 2 27 246 3256 9 true 10 [0,7,60,79,90,96,99]
  | 711 => row 1 2 27 246 3258 9 true 10 [0,18,56,60,85,91,99]
  | 712 => row 1 2 27 246 3258 9 true 10 [0,18,60,89,91,96,99]
  | 713 => row 1 2 27 247 3258 9 true 10 [0,19,60,91,96,99]
  | 714 => row 1 2 27 247 3265 9 true 10 [0,60,96,99]
  | 715 => row 1 2 27 247 3268 9 true 10 [0,6,60,79,90,97,99]
  | 716 => row 1 2 27 247 3268 9 true 10 [0,6,10,60,79,91,97,99]
  | 717 => row 1 2 27 247 3268 9 true 10 [0,7,60,79,90,96,97,99]
  | 718 => row 1 2 27 247 3268 9 true 10 [0,7,10,60,79,91,96,97,99]
  | 719 => row 1 2 27 247 3268 9 true 10 [0,19,60,79,91,96,97,99]
  | 720 => row 1 2 27 247 3268 9 true 10 [0,18,60,79,89,91,96,97,99]
  | 721 => row 1 2 27 247 3268 9 true 10 [0,60,79,89,96,97,98,99]
  | 722 => row 1 2 27 247 3270 9 true 10 [0,6,7,60,79,90,99]
  | 723 => row 1 2 27 247 3270 9 true 10 [0,18,56,60,85,91,99]
  | 724 => row 1 2 27 247 3270 9 true 10 [0,7,60,79,90,96,99]
  | 725 => row 1 2 27 247 3270 9 true 10 [0,19,60,91,96,99]
  | 726 => row 1 2 27 247 3270 9 true 10 [0,18,60,89,91,96,99]
  | 727 => row 1 2 27 247 3271 9 true 10 [0,6,7,60,79,90,99]
  | 728 => row 1 2 27 247 3271 9 true 10 [0,18,56,60,85,91,99]
  | 729 => row 1 2 27 247 3271 9 true 10 [0,7,60,79,90,96,99]
  | 730 => row 1 2 27 247 3271 9 true 10 [0,19,60,91,96,99]
  | 731 => row 1 2 27 247 3271 9 true 10 [0,18,60,89,91,96,99]
  | 732 => row 1 2 27 247 3271 9 true 10 [0,6,60,79,90,97,99]
  | 733 => row 1 2 27 247 3271 9 true 10 [0,6,10,60,79,91,97,99]
  | 734 => row 1 2 27 247 3271 9 true 10 [0,7,10,60,79,91,96,97,99]
  | 735 => row 1 2 27 247 3271 9 true 10 [0,60,79,89,96,97,98,99]
  | _ => row 1 2 27 247 3271 9 true 10 [0,60,79,89,96,97,98,99]

def stateAt (i : ℕ) : State :=
(if i<352 then (if i<160 then (if i<64 then (if i<32 then stateAt_0 i else stateAt_32 i) else (if i<96 then stateAt_64 i else (if i<128 then stateAt_96 i else stateAt_128 i))) else (if i<256 then (if i<192 then stateAt_160 i else (if i<224 then stateAt_192 i else stateAt_224 i)) else (if i<288 then stateAt_256 i else (if i<320 then stateAt_288 i else stateAt_320 i)))) else (if i<544 then (if i<448 then (if i<384 then stateAt_352 i else (if i<416 then stateAt_384 i else stateAt_416 i)) else (if i<480 then stateAt_448 i else (if i<512 then stateAt_480 i else stateAt_512 i))) else (if i<640 then (if i<576 then stateAt_544 i else (if i<608 then stateAt_576 i else stateAt_608 i)) else (if i<672 then stateAt_640 i else (if i<704 then stateAt_672 i else stateAt_704 i)))))

private def edgeCode_0 (i : ℕ) : ℕ :=
match i with
  | 0 => 700587860578833774342569984
  | 1 => 701797966991195021910212609
  | 2 => 622172207456440874434562
  | 3 => 623352800203058193629187
  | 4 => 624533392949675512823812
  | 5 => 426716064693354501
  | 6 => 699377754166472526774927360
  | 7 => 619811021963206236045312
  | 8 => 620991614709823555239937
  | 9 => 619811021963206236045312
  | 10 => 619811021963206236045312
  | 11 => 624533392949675512823812
  | 12 => 619811021963206236045312
  | 13 => 619811021963206236045312
  | 14 => 625713980066793297805312
  | 15 => 625713982318593111490562
  | 16 => 625713983444493018333187
  | 17 => 625713980066793297805312
  | 18 => 625713980066793297805312
  | 19 => 625713980066793297805312
  | 20 => 625713980066793297805312
  | 21 => 625713980066793297805312
  | 22 => 625713980066793297805312
  | 23 => 625713980066793297805312
  | 24 => 702385901617186393762562048
  | 25 => 703594827437926923917852673
  | 26 => 423338364972826626
  | 27 => 424464264879669251
  | 28 => 426716064693354501
  | 29 => 423338364972826626
  | 30 => 424464264879669251
  | 31 => 421086565159141376
  | _ => 421086565159141376

private def edgeCode_32 (i : ℕ) : ℕ :=
match i with
  | 32 => 422212465065984001
  | 33 => 421086565159141376
  | 34 => 422212465065984001
  | 35 => 625713986822192738861063
  | 36 => 626894579568810058055688
  | 37 => 625713989073992552546313
  | 38 => 625713990199892459388938
  | 39 => 628075174567227190935563
  | 40 => 625713992451692273074188
  | 41 => 625713993577592179916813
  | 42 => 625713558980228138663936
  | 43 => 625713558980228138663936
  | 44 => 0
  | 45 => 0
  | 46 => 0
  | 47 => 0
  | 48 => 0
  | 49 => 0
  | 50 => 0
  | 51 => 705433008604894733424132110
  | 52 => 630436361186361736167438
  | 53 => 630436361186361736167438
  | 54 => 630436362312261643010063
  | 55 => 630436363438161549852688
  | 56 => 705434189199893150557011985
  | 57 => 705434188760792186888388608
  | 58 => 630435925463097788071936
  | 59 => 630435925463097788071936
  | 60 => 630436365689961363537938
  | 61 => 630436366815861270380563
  | 62 => 631616959562478589575188
  | 63 => 632797552309095908769813
  | _ => 632797552309095908769813

private def edgeCode_64 (i : ℕ) : ℕ :=
match i with
  | 64 => 633978145055713227964438
  | 65 => 635158737802330547159063
  | 66 => 451485862643892252
  | 67 => 706012679101925982365286424
  | 68 => 707221604922666512520577049
  | 69 => 449234062830207002
  | 70 => 450359962737049627
  | 71 => 707221604922666512520577048
  | 72 => 707221604922666512520577049
  | 73 => 449234062830207002
  | 74 => 450359962737049627
  | 75 => 448108162923364377
  | 76 => 446982263016521752
  | 77 => 448108162923364377
  | 78 => 453737662457577502
  | 79 => 457115362178105377
  | 80 => 458241262084948002
  | 81 => 452611762550734877
  | 82 => 452611762550734877
  | 83 => 452611762550734877
  | 84 => 454863562364420127
  | 85 => 455989462271262752
  | 86 => 459367161991790627
  | 87 => 460493061898633252
  | 88 => 636339345185646655307813
  | 89 => 637519937932263974502438
  | 90 => 638700530678881293697063
  | 91 => 637519937932263974502438
  | 92 => 638700530678881293697063
  | 93 => 639881123425498612891688
  | 94 => 639881123425498612891688
  | 95 => 641061716172115932086313
  | _ => 641061716172115932086313

private def edgeCode_96 (i : ℕ) : ℕ :=
match i with
  | 96 => 642242308918733251280938
  | 97 => 642242308918733251280938
  | 98 => 643422901665350570475563
  | 99 => 644603493286067982827563
  | 100 => 469500261153374252
  | 101 => 470626161060216877
  | 102 => 471752060967059502
  | 103 => 472877960873902127
  | 104 => 474003860780744752
  | 105 => 475129760687587377
  | 106 => 476255660594430002
  | 107 => 709076313910705403994308608
  | 108 => 710286420321940751655108608
  | 109 => 648144799773858973351936
  | 110 => 649325391394576385703936
  | 111 => 650505983015293798055936
  | 112 => 0
  | 113 => 711494165549934664491204608
  | 114 => 712704271961170012152004608
  | 115 => 648144799773858973351936
  | 116 => 649325391394576385703936
  | 117 => 645783616532424148647936
  | 118 => 645783616532424148647936
  | 119 => 645783616532424148647936
  | 120 => 650505983015293798055936
  | 121 => 645783616532424148647936
  | 122 => 645783616532424148647936
  | 123 => 0
  | 124 => 0
  | 125 => 0
  | 126 => 0
  | 127 => 711500068508038251552964608
  | _ => 711500068508038251552964608

private def edgeCode_128 (i : ℕ) : ℕ :=
match i with
  | 128 => 651686574636011210407936
  | 129 => 0
  | 130 => 711500068508038251552964608
  | 131 => 712710174919273599213764608
  | 132 => 655228349498163447463936
  | 133 => 654047757877446035111936
  | 134 => 651686574636011210407936
  | 135 => 656409418500441361088563
  | 136 => 656409418500441361088563
  | 137 => 656409418500441361088563
  | 138 => 656409418500441361088563
  | 139 => 656409418500441361088563
  | 140 => 656409418500441361088563
  | 141 => 656409418500441361088563
  | 142 => 656409418500441361088563
  | 143 => 656409418500441361088563
  | 144 => 713923823583878559519735860
  | 145 => 713923823583878559519735860
  | 146 => 657589532739598272167936
  | 147 => 657589532739598272167936
  | 148 => 657589532739598272167936
  | 149 => 657589532739598272167936
  | 150 => 657590011247058680283188
  | 151 => 657590011247058680283188
  | 152 => 658770602867776092635188
  | 153 => 657590011247058680283188
  | 154 => 665854152592080566747188
  | 155 => 478507460408115252
  | 156 => 478507460408115252
  | 157 => 478507460408115252
  | 158 => 715135110587860524499730485
  | 159 => 716345216999095872160530485
  | _ => 716345216999095872160530485

private def edgeCode_160 (i : ℕ) : ℕ :=
match i with
  | 160 => 662312379981728143376438
  | 161 => 663492972728345462571063
  | 162 => 664673562097263061237813
  | 163 => 715135110587860524499730485
  | 164 => 716345216999095872160530485
  | 165 => 662312379981728143376438
  | 166 => 663492972728345462571063
  | 167 => 716893011514486451620282424
  | 168 => 716893011515612351527125049
  | 169 => 484136959942328377
  | 170 => 716893011515612351527125049
  | 171 => 716893011515612351527125049
  | 172 => 485262859849171002
  | 173 => 486388759756013627
  | 174 => 484136959942328377
  | 175 => 484136959942328377
  | 176 => 0
  | 177 => 0
  | 178 => 0
  | 179 => 0
  | 180 => 487514659662856252
  | 181 => 487514659662856252
  | 182 => 488640559569698877
  | 183 => 488640559569698877
  | 184 => 489766459476541502
  | 185 => 490892359383384127
  | 186 => 489766459476541502
  | 187 => 492018259290226752
  | 188 => 492018259290226752
  | 189 => 493144159197069377
  | 190 => 494270059103912002
  | 191 => 0
  | _ => 0

private def edgeCode_192 (i : ℕ) : ℕ :=
match i with
  | 192 => 0
  | 193 => 718101936851090021833244672
  | 194 => 719310862670704652081692672
  | 195 => 0
  | 196 => 0
  | 197 => 0
  | 198 => 0
  | 199 => 0
  | 200 => 0
  | 201 => 0
  | 202 => 0
  | 203 => 720519788490319282330140672
  | 204 => 0
  | 205 => 0
  | 206 => 720519788490319282330140672
  | 207 => 0
  | 208 => 0
  | 209 => 0
  | 210 => 0
  | 211 => 0
  | 212 => 0
  | 213 => 0
  | 214 => 0
  | 215 => 0
  | 216 => 0
  | 217 => 0
  | 218 => 0
  | 219 => 0
  | 220 => 0
  | 221 => 0
  | 222 => 0
  | 223 => 0
  | _ => 0

private def edgeCode_224 (i : ℕ) : ℕ :=
match i with
  | 224 => 0
  | 225 => 721728714309933912578588672
  | 226 => 722937640129548542827036672
  | 227 => 724146565949163173075484672
  | 228 => 0
  | 229 => 0
  | 230 => 0
  | 231 => 725355492264173762334687299
  | 232 => 496521858917597252
  | 233 => 725355492264173762334687299
  | 234 => 726564418084914292489977924
  | 235 => 497647758824439877
  | 236 => 498773658731282502
  | 237 => 496521858917597252
  | 238 => 726564418084914292489977924
  | 239 => 725355492268677363035799623
  | 240 => 726564418089417892117348424
  | 241 => 502151358451810377
  | 242 => 503277258358653002
  | 243 => 504403158265495627
  | 244 => 0
  | 245 => 0
  | 246 => 0
  | 247 => 0
  | 248 => 505529058172338252
  | 249 => 506654958079180877
  | 250 => 792281625143151156793425526862
  | 251 => 507780857986023502
  | 252 => 507780857986023502
  | 253 => 508906757892866127
  | 254 => 510032657799708752
  | 255 => 793519565181928756210338627584
  | _ => 793519565181928756210338627584

private def edgeCode_256 (i : ℕ) : ℕ :=
match i with
  | 256 => 794757505221725295042944303185
  | 257 => 667034776863895277535313
  | 258 => 668215368484612689887313
  | 259 => 667034265705337570983936
  | 260 => 668214857326054983335936
  | 261 => 511158557706551377
  | 262 => 669395961231230009081938
  | 263 => 670576553977847328276563
  | 264 => 671757146724464647471188
  | 265 => 672937739471081966665813
  | 266 => 514536257427079252
  | 267 => 515662157333921877
  | 268 => 674118332217699285860438
  | 269 => 516788057240764502
  | 270 => 517913957147607127
  | 271 => 675298407050359457447936
  | 272 => 676478998671076869799936
  | 273 => 678840181912511694503936
  | 274 => 676479517710933924249688
  | 275 => 677659590291794282151936
  | 276 => 520165756961292377
  | 277 => 521291656868135002
  | 278 => 680021295950785881833563
  | 279 => 681201888697403201028188
  | 280 => 524669356588662877
  | 281 => 524669356588662877
  | 282 => 525795256495505502
  | 283 => 525795256495505502
  | 284 => 526921156600528991
  | 285 => 0
  | 286 => 0
  | 287 => 528047056309190752
  | _ => 528047056309190752

private def edgeCode_288 (i : ℕ) : ℕ :=
match i with
  | 288 => 529172956216033377
  | 289 => 530298856122876002
  | 290 => 531424756029718627
  | 291 => 0
  | 292 => 0
  | 293 => 0
  | 294 => 0
  | 295 => 0
  | 296 => 0
  | 297 => 0
  | 298 => 532550655936561252
  | 299 => 533676555843403877
  | 300 => 534802455750246502
  | 301 => 0
  | 302 => 535928355657089127
  | 303 => 537054255563931752
  | 304 => 538180155470774377
  | 305 => 0
  | 306 => 0
  | 307 => 539306055377617002
  | 308 => 535928355657089127
  | 309 => 537054255563931752
  | 310 => 538180155470774377
  | 311 => 0
  | 312 => 0
  | 313 => 539306055377617002
  | 314 => 537054255563931752
  | 315 => 538180155470774377
  | 316 => 537054255563931752
  | 317 => 539306055377617002
  | 318 => 795995445260499516760336105472
  | 319 => 0
  | _ => 0

private def edgeCode_320 (i : ℕ) : ℕ :=
match i with
  | 320 => 0
  | 321 => 0
  | 322 => 0
  | 323 => 0
  | 324 => 0
  | 325 => 0
  | 326 => 0
  | 327 => 0
  | 328 => 0
  | 329 => 0
  | 330 => 0
  | 331 => 0
  | 332 => 0
  | 333 => 0
  | 334 => 0
  | 335 => 0
  | 336 => 0
  | 337 => 0
  | 338 => 797233385299784897035036000256
  | 339 => 797233385299784897035036000256
  | 340 => 798471325339070277309935124480
  | 341 => 799709265378355657584834248704
  | 342 => 0
  | 343 => 800947205417641037859733372928
  | 344 => 802185145456926418134632497152
  | 345 => 803423085496211798409531621376
  | 346 => 798471325339070277309935124480
  | 347 => 800947205417641037859733372928
  | 348 => 804661025535497178684430745600
  | 349 => 805898965574782558959329869824
  | 350 => 805898965574782558959530147840
  | 351 => 805898965574782558959329869824
  | _ => 805898965574782558959329869824

private def edgeCode_352 (i : ℕ) : ℕ :=
match i with
  | 352 => 807136905614067939234228994048
  | 353 => 808374845653353319509128118272
  | 354 => 809612785692638699784027242496
  | 355 => 810850725731924080058926366720
  | 356 => 813326605810494840608724615168
  | 357 => 812088665771209460333825490944
  | 358 => 814564545849780220883623739392
  | 359 => 0
  | 360 => 0
  | 361 => 0
  | 362 => 201326592
  | 363 => 0
  | 364 => 0
  | 365 => 0
  | 366 => 0
  | 367 => 201326592
  | 368 => 0
  | 369 => 0
  | 370 => 0
  | 371 => 0
  | 372 => 0
  | 373 => 0
  | 374 => 540431955486834795
  | 375 => 541557855394725996
  | 376 => 815802485889608284913825480813
  | 377 => 817040425928894791088632496238
  | 378 => 544935555118399599
  | 379 => 818278365968182423163347402864
  | 380 => 540431955486834795
  | 381 => 203423744
  | 382 => 540431955486834795
  | 383 => 540431955486834795
  | _ => 540431955486834795

private def edgeCode_384 (i : ℕ) : ℕ :=
match i with
  | 384 => 544935555118399599
  | 385 => 540431955284459627
  | 386 => 0
  | 387 => 727773343408007064023203840
  | 388 => 204472320
  | 389 => 205520896
  | 390 => 727773343408007064023203840
  | 391 => 202375168
  | 392 => 202375168
  | 393 => 202375168
  | 394 => 202375168
  | 395 => 202375168
  | 396 => 727773343408007063820828672
  | 397 => 547187354927890545
  | 398 => 548313254835781746
  | 399 => 204472320
  | 400 => 205520896
  | 401 => 558446354001559675
  | 402 => 549439154743672947
  | 403 => 550565054651564148
  | 404 => 202375168
  | 405 => 203423744
  | 406 => 202375168
  | 407 => 203423744
  | 408 => 551690954561552501
  | 409 => 209715200
  | 410 => 552816854470492278
  | 411 => 553942754377334903
  | 412 => 555068654285226104
  | 413 => 556194553980256377
  | 414 => 0
  | 415 => 557320453887099002
  | _ => 557320453887099002

private def edgeCode_416 (i : ℕ) : ℕ :=
match i with
  | 416 => 728982269783816248049533049
  | 417 => 819516306006921741983220236288
  | 418 => 820754246046207122258119360512
  | 419 => 823230126124777882807917608960
  | 420 => 820754246046766694511820144764
  | 421 => 821992186086053200686626111613
  | 422 => 823230126125339706861432078462
  | 423 => 821992186085492502533018484736
  | 424 => 562949953634173055
  | 425 => 212860928
  | 426 => 212860928
  | 427 => 213909504
  | 428 => 214958080
  | 429 => 562949953637318783
  | 430 => 562949953421312127
  | 431 => 0
  | 432 => 0
  | 433 => 217055232
  | 434 => 564075853546258560
  | 435 => 219152384
  | 436 => 219152384
  | 437 => 219152384
  | 438 => 0
  | 439 => 565201753459392641
  | 440 => 566327653362040962
  | 441 => 567453553269932163
  | 442 => 222298112
  | 443 => 223346688
  | 444 => 567453553269932163
  | 445 => 221249536
  | 446 => 222298112
  | 447 => 223346688
  | _ => 223346688

private def edgeCode_448 (i : ℕ) : ℕ :=
match i with
  | 448 => 567453553269932163
  | 449 => 566327653362040962
  | 450 => 567453553269932163
  | 451 => 568579453182017668
  | 452 => 229638144
  | 453 => 230686720
  | 454 => 569705353087811717
  | 455 => 569705353087811717
  | 456 => 569705353087811717
  | 457 => 227540992
  | 458 => 228589568
  | 459 => 570831253000945798
  | 460 => 232783872
  | 461 => 233832448
  | 462 => 233832448
  | 463 => 234881024
  | 464 => 233832448
  | 465 => 234881024
  | 466 => 730191195047236324317724672
  | 467 => 730191195047236324317724672
  | 468 => 730191195047236324317724672
  | 469 => 0
  | 470 => 0
  | 471 => 731400120866850954566172672
  | 472 => 731400120866850954566172672
  | 473 => 0
  | 474 => 0
  | 475 => 0
  | 476 => 824468066164063263082816733184
  | 477 => 825706006203348643357715857408
  | 478 => 826943946242634023632614981632
  | 479 => 825706006203348643357715857408
  | _ => 825706006203348643357715857408

private def edgeCode_480 (i : ℕ) : ℕ :=
match i with
  | 480 => 732609046686465584814620672
  | 481 => 0
  | 482 => 828181886281919403907514105856
  | 483 => 829419826321204784182413230080
  | 484 => 0
  | 485 => 830657766360490164457312354304
  | 486 => 0
  | 487 => 0
  | 488 => 828181886281919403907514105856
  | 489 => 829419826321204784182413230080
  | 490 => 0
  | 491 => 0
  | 492 => 0
  | 493 => 0
  | 494 => 732609046686465584814620672
  | 495 => 0
  | 496 => 830657766360490164457312354304
  | 497 => 831895706399775544732211478528
  | 498 => 828181886281919403907514105856
  | 499 => 833133646439060925007110602752
  | 500 => 0
  | 501 => 0
  | 502 => 836847466556917065831807975424
  | 503 => 0
  | 504 => 0
  | 505 => 835609526517631685556908851200
  | 506 => 834371586478346305282009726976
  | 507 => 0
  | 508 => 733817972506080215298998272
  | 509 => 735026898325694845311516672
  | 510 => 0
  | 511 => 0
  | _ => 0

private def edgeCode_512 (i : ℕ) : ℕ :=
match i with
  | 512 => 0
  | 513 => 0
  | 514 => 0
  | 515 => 0
  | 516 => 0
  | 517 => 838085406596202446106707099648
  | 518 => 838085406596202446106707099648
  | 519 => 839323346635487826381606223872
  | 520 => 840561286674773206656505348096
  | 521 => 840561286674773206656505348096
  | 522 => 841799226714058586931404472320
  | 523 => 841799226714058586931404472320
  | 524 => 0
  | 525 => 236978176
  | 526 => 238026752
  | 527 => 239075328
  | 528 => 240123904
  | 529 => 241172480
  | 530 => 236978176
  | 531 => 238026752
  | 532 => 241172480
  | 533 => 571957152918274048
  | 534 => 571957152918274048
  | 535 => 571957152676052992
  | 536 => 0
  | 537 => 571957152676052992
  | 538 => 0
  | 539 => 242221056
  | 540 => 242221056
  | 541 => 243269632
  | 542 => 0
  | 543 => 0
  | _ => 0

private def edgeCode_544 (i : ℕ) : ℕ :=
match i with
  | 544 => 0
  | 545 => 0
  | 546 => 0
  | 547 => 244318208
  | 548 => 245366784
  | 549 => 246415360
  | 550 => 247463936
  | 551 => 248512512
  | 552 => 244318208
  | 553 => 245366784
  | 554 => 246415360
  | 555 => 247463936
  | 556 => 573083052832456704
  | 557 => 573083052833505280
  | 558 => 254803968
  | 559 => 250609664
  | 560 => 251658240
  | 561 => 252706816
  | 562 => 253755392
  | 563 => 254803968
  | 564 => 0
  | 565 => 574208952489738240
  | 566 => 575334852396580864
  | 567 => 574208952489738240
  | 568 => 575334852396580864
  | 569 => 255852544
  | 570 => 256901120
  | 571 => 576460752561373184
  | 572 => 577586652469264384
  | 573 => 578712552377155584
  | 574 => 260046848
  | 575 => 580964352191889408
  | _ => 580964352191889408

private def edgeCode_576 (i : ℕ) : ℕ :=
match i with
  | 576 => 579838452283998208
  | 577 => 580964352191889408
  | 578 => 843037166753344316851263373312
  | 579 => 262144000
  | 580 => 262144000
  | 581 => 0
  | 582 => 0
  | 583 => 262144000
  | 584 => 263192576
  | 585 => 264241152
  | 586 => 265289728
  | 587 => 266338304
  | 588 => 265289728
  | 589 => 266338304
  | 590 => 736235824145309475559964672
  | 591 => 737444749964924105808412672
  | 592 => 0
  | 593 => 0
  | 594 => 0
  | 595 => 0
  | 596 => 0
  | 597 => 0
  | 598 => 0
  | 599 => 0
  | 600 => 0
  | 601 => 0
  | 602 => 738653675784538736056860672
  | 603 => 738653675784538736056860672
  | 604 => 739862601604153366305308672
  | 605 => 739862601604153366305308672
  | 606 => 0
  | 607 => 741071527423767996553756672
  | _ => 741071527423767996553756672

private def edgeCode_608 (i : ℕ) : ℕ :=
match i with
  | 608 => 0
  | 609 => 0
  | 610 => 0
  | 611 => 0
  | 612 => 0
  | 613 => 0
  | 614 => 0
  | 615 => 0
  | 616 => 0
  | 617 => 846750986871200460974233485312
  | 618 => 849226866949771223723054989312
  | 619 => 850464806989056605097465741312
  | 620 => 844275106792629698225411981312
  | 621 => 847988926910485842348644237312
  | 622 => 851702747028341986471876493312
  | 623 => 845513046831915079599822733312
  | 624 => 852940687067627367846287245312
  | 625 => 854178627106912749220697997312
  | 626 => 855416567146198130595108749312
  | 627 => 856654507185483511969519501312
  | 628 => 857892447224768893343930253312
  | 629 => 859130387264054274718341005312
  | 630 => 860368327303339656092751757312
  | 631 => 861606267342625037467162509312
  | 632 => 862844207381910418841573261312
  | 633 => 864082147421195800215984013312
  | 634 => 865320087460481181590394765312
  | 635 => 866558027499766562964805517312
  | 636 => 0
  | 637 => 0
  | 638 => 0
  | 639 => 0
  | _ => 0

private def edgeCode_640 (i : ℕ) : ℕ :=
match i with
  | 640 => 582090252105023488
  | 641 => 583216151744479232
  | 642 => 0
  | 643 => 867795967539636286390867591168
  | 644 => 869033907578921667765278343168
  | 645 => 870271847617622707088037773312
  | 646 => 871509787656908088462448525312
  | 647 => 869033907578337325713627021312
  | 648 => 875223607774764232585680781312
  | 649 => 876461547814049613960091533312
  | 650 => 875223607774764232585680781312
  | 651 => 869033907578921667765278343168
  | 652 => 870271847617622707088037773312
  | 653 => 876461547814049613960091533312
  | 654 => 869033907578337325713627021312
  | 655 => 869033907578337325713627021312
  | 656 => 869033907578337325713627021312
  | 657 => 869033907578337325713627021312
  | 658 => 869033907578921667765278343168
  | 659 => 871014128070866089714839977984
  | 660 => 871509787656908088462448525312
  | 661 => 872747727696193469836859277312
  | 662 => 871014128070866089714839977984
  | 663 => 869777396957400322970677673984
  | 664 => 871014128070866089714839977984
  | 665 => 874730366040361463098569129984
  | 666 => 879683335123322603226460585984
  | 667 => 878446604009856836482298281984
  | 668 => 879685752974961832486957481984
  | 669 => 749534008161070408292892672
  | 670 => 0
  | 671 => 0
  | _ => 0

private def edgeCode_672 (i : ℕ) : ℕ :=
match i with
  | 672 => 750742933980685038541340672
  | 673 => 751951859800299668789788672
  | 674 => 749534008161070408292892672
  | 675 => 0
  | 676 => 0
  | 677 => 880175367931905758083323789312
  | 678 => 882166468756811053756772777984
  | 679 => 882651248010476520832145293312
  | 680 => 882651248010476520832145293312
  | 681 => 883889188049761902206556045312
  | 682 => 886365068128332664955377549312
  | 683 => 891316828285474190453020557312
  | 684 => 892554768324759567429384798208
  | 685 => 892554768324759571827431309312
  | 686 => 885127128089047283580966797312
  | 687 => 887603008167618046329788301312
  | 688 => 888840948206903427704199053312
  | 689 => 893309138036784568708276158464
  | 690 => 885882706726306427140501929984
  | 691 => 888359795730696804519571881984
  | 692 => 890836884735087181898641833984
  | 693 => 892076033700192177903301033984
  | 694 => 887125482468870267035906473984
  | 695 => 893309138036784568708276158464
  | 696 => 885882706726306427140501929984
  | 697 => 888359795730696804519571881984
  | 698 => 890836884735087181898641833984
  | 699 => 892076033700192177903301033984
  | 700 => 887125482468870267035906473984
  | 701 => 761623266943810562242379776
  | 702 => 761623266943810562242379776
  | 703 => 762832192176831341025820672
  | _ => 762832192176831341025820672

private def edgeCode_704 (i : ℕ) : ℕ :=
match i with
  | 704 => 0
  | 705 => 0
  | 706 => 764041117996445971274268672
  | 707 => 0
  | 708 => 767667895455289862019612672
  | 709 => 893792708364044953201842061312
  | 710 => 896268588442615715950663565312
  | 711 => 895030648403330334576252813312
  | 712 => 899510927490822153931256233984
  | 713 => 898271778525717157926597033984
  | 714 => 770085747682238873888358400
  | 715 => 906943403429812900698714537984
  | 716 => 908182552394917896703373737984
  | 717 => 903228374386137141945233833984
  | 718 => 909418074582564048817287593984
  | 719 => 904466314425422523319644585984
  | 720 => 905704254464707904694055337984
  | 721 => 910656014622437149943070195712
  | 722 => 900751285381746764566163881984
  | 723 => 901220348599757241448306573312
  | 724 => 903228374386137141945233833984
  | 725 => 904466314425422523319644585984
  | 726 => 905704254464707904694055337984
  | 727 => 900751285381746764566163881984
  | 728 => 901220348599757241448306573312
  | 729 => 903228374386137141945233833984
  | 730 => 904466314425422523319644585984
  | 731 => 905704254464707904694055337984
  | 732 => 906943403429812900698714537984
  | 733 => 908182552394917896703373737984
  | 734 => 909418074582564048817287593984
  | 735 => 910656014622438275842977038336
  | _ => 910656014622438275842977038336

def edgeCode (i : ℕ) : ℕ :=
(if i<352 then (if i<160 then (if i<64 then (if i<32 then edgeCode_0 i else edgeCode_32 i) else (if i<96 then edgeCode_64 i else (if i<128 then edgeCode_96 i else edgeCode_128 i))) else (if i<256 then (if i<192 then edgeCode_160 i else (if i<224 then edgeCode_192 i else edgeCode_224 i)) else (if i<288 then edgeCode_256 i else (if i<320 then edgeCode_288 i else edgeCode_320 i)))) else (if i<544 then (if i<448 then (if i<384 then edgeCode_352 i else (if i<416 then edgeCode_384 i else edgeCode_416 i)) else (if i<480 then edgeCode_448 i else (if i<512 then edgeCode_480 i else edgeCode_512 i))) else (if i<640 then (if i<576 then edgeCode_544 i else (if i<608 then edgeCode_576 i else edgeCode_608 i)) else (if i<672 then edgeCode_640 i else (if i<704 then edgeCode_672 i else edgeCode_704 i)))))

def nextID (i d : ℕ) := edgeCode i / 1024^d % 1024
def num : ℕ := 736
def initialID : ℕ := 6
private def verify (i : ℕ) := goodEnd (stateAt i) && (List.range 10).all fun d =>
  let j := nextID i d
  !(allowed (stateAt i) d) || (decide (j<num) && covers (stateAt i) (stateAt j) d)
theorem initial_correct : stateAt initialID = start := rfl
theorem initial_lt : initialID<num := by decide
private theorem verify_block : ∀ b : Fin 46, ((List.range 16).all (fun j => verify (b.val*16+j)))=true := by
  intro b
  fin_cases b <;> decide +kernel
theorem verify_all (i : ℕ) (hi : i<num) : goodEnd (stateAt i)=true ∧
    ∀ d<10, allowed (stateAt i) d=true → nextID i d<num ∧ covers (stateAt i) (stateAt (nextID i d)) d=true := by
  have hb := verify_block ⟨i/16,by change i<736 at hi; omega⟩
  have hv := List.all_eq_true.mp hb (i%16) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  rw [show i/16*16+i%16=i by omega] at hv
  obtain ⟨hc,hd⟩:=Bool.and_eq_true_iff.mp hv
  refine ⟨hc,?_⟩
  intro d dlt ha
  have r:=List.all_eq_true.mp hd d (List.mem_range.mpr dlt)
  simpa [ha] using r
end McCarty.Nine

namespace McCarty.Nine

def win (x i : ℕ) := 100*(2*x)/10^i%100
def prevDigit (x i : ℕ) := 10*(2*x)/10^i%10
def dig (x i : ℕ) := x/10^i%10
def phase (x i : ℕ) := if i=0 then 11 else if i=1 then x%10 else 10

structure At (x i : ℕ) (s : State) : Prop where
  carry : ∀ m, mult m*(x/10^i)+s.carry m=(mult m*x)/10^i
  prev : s.prev=prevDigit x i
  flag : s.nine=true ↔ ∃ j < i, dig x j=9
  tag : s.tag=phase x i
  hist : ∀ v∈s.hist, ∃ j ≤ i, win x j=v

theorem at_start (x : ℕ) : At x 0 start := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro m; fin_cases m <;> simp [start,row]
  · simp [start,row,prevDigit]
  · simp [start,row]
  · simp [start,row,phase]
  · simp [start,row,win]

theorem digit_column {x i : ℕ} {s : State} (h : At x i s) (m : Fin 5) :
    column s (dig x i) m%10=dig (mult m*x) i := by
  have e := h.carry m
  unfold column dig
  rw [←e]
  exact ((Nat.mod_modEq (x/10^i) 10).mul_left (mult m)).add_right (s.carry m)

theorem carry_next {x i : ℕ} {s : State} (h : At x i s) (m : Fin 5) :
    mult m*(x/10^(i+1))+(column s (dig x i) m)/10=(mult m*x)/10^(i+1) := by
  simp only [pow_succ,←Nat.div_div_eq_div_mul]
  rw [←h.carry m]
  let q:=x/10^i
  change mult m*(q/10)+(mult m*(q%10)+s.carry m)/10=(mult m*q+s.carry m)/10
  have he : mult m*q = mult m*(q%10) + 10*(mult m*(q/10)) := by
    conv_lhs => rw [←Nat.mod_add_div q 10]
    ring
  rw [he,show mult m*(q%10)+10*(mult m*(q/10))+s.carry m=10*(mult m*(q/10))+(mult m*(q%10)+s.carry m) by omega,
    Nat.mul_add_div (by decide : 0<10)]

private theorem ten_shift (a i : ℕ) : 10*a/10^(i+1) = a/10^i := by
  rw [pow_succ',Nat.mul_div_mul_left _ _ (by decide : 0<10)]

theorem prev_next (x i : ℕ) : prevDigit x (i+1)=dig (2*x) i := by
  simp only [prevDigit,dig,ten_shift]

theorem win_next (x i : ℕ) : win x (i+1) = 10*dig (2*x) i+prevDigit x i := by
  unfold win dig prevDigit
  rw [show 100*(2*x)=10*(10*(2*x)) by ring,ten_shift]
  have eq : (10*(2*x)/10^i)/10=(2*x)/10^i := by
    rw [Nat.div_div_eq_div_mul,←pow_succ,ten_shift]
  omega

theorem safe_iff (v : ℕ) : safe v=true ↔ v%10≠2 ∧ v%10≠3 := by simp [safe]

private theorem clean_safe {n : ℕ} (h : Clean n) (i : ℕ) : safe (n/10^i)=true :=
  (safe_iff _).2 (clean_digit h i)

theorem tag_allowed {x : ℕ} (hu : x%10≠0) (hs : Clean (x*x)) (i : ℕ) :
    tagOK (phase x i) (dig x i)=true := by
  cases i with
  | zero =>
    simp only [phase,dig,pow_zero,Nat.div_one,tagOK]
    have e : x%10*(x%10)%10=x*x%10 := (Nat.mul_mod x x 10).symm
    have hh:=clean_digit hs 0
    simp only [pow_zero,Nat.div_one] at hh
    simp [hu,safe,e,hh.1,hh.2]
  | succ i =>
    cases i with
    | zero =>
      have ll:=Nat.mod_lt x (by decide : 0<10)
      have hh:=clean_digit hs 1
      simp only [pow_one] at hh
      have eq : 10*(x/10%10)+x%10=x%100 := by omega
      have eq' : (x%100)^2%100=x*x%100 := by rw [pow_two]; exact (Nat.mul_mod x x 100).symm
      change tagOK (x%10) (x/10%10)=true
      rw [tagOK,if_neg (by omega),if_pos ll,eq,safe_iff]
      omega
    | succ i => simp [phase,tagOK]
      
theorem tag_next (x i : ℕ) : tagAfter (phase x i) (dig x i)=phase x (i+1) := by
  cases i with
  | zero => simp [phase,dig,tagAfter]
  | succ i =>
    cases i with
    | zero => have := Nat.mod_lt x (by decide : 0<10); simp [phase,tagAfter,show x%10≠11 by omega]
    | succ i => simp [phase,tagAfter]

end McCarty.Nine

namespace McCarty.Nine

def Windows (x : ℕ) := ∀ a b : ℕ, a<b → ∃ c : ℕ, c≤1 ∧
  (win x a+win x b+c)/10%10≠2 ∧ (win x a+win x b+c)/10%10≠3

theorem window_eq {x i : ℕ} {s : State} (h : At x i s) :
    window s (dig x i) = win x (i+1) := by
  rw [window,h.prev,digit_column h,win_next]; rfl

theorem allowed_at {x i : ℕ} {s : State} (h : At x i s) (hu : x%10≠0)
    (hm : ∀ m ∈ ([2,3,28,248,3272] : List ℕ), Clean (m*x)) (hs : Clean (x*x)) (hw : Windows x) :
    allowed s (dig x i)=true := by
  simp only [allowed,Bool.and_eq_true_iff,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨h.tag ▸ tag_allowed hu hs i,?_⟩,?_⟩
  · intro m
    have hm' : mult m ∈ ([2,3,28,248,3272] : List ℕ) := by fin_cases m <;> simp [mult]
    rw [safe_iff,digit_column h]
    exact clean_digit (hm _ hm') i
  · intro v hv
    obtain ⟨j,hj,rfl⟩:=h.hist v hv
    obtain ⟨c,hc,h2,h3⟩:=hw j (i+1) (by omega)
    rw [window_eq h]
    simp only [compatible,Bool.or_eq_true,safe_iff]
    interval_cases c
    · exact Or.inl ⟨by simpa using h2,by simpa using h3⟩
    · exact Or.inr ⟨h2,h3⟩

theorem covers_next {x i : ℕ} {s t : State} (h : At x i s) (cov : covers s t (dig x i)=true) :
    At x (i+1) t := by
  simp only [covers,Bool.and_eq_true_iff,beq_iff_eq,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at cov
  obtain ⟨⟨⟨⟨hc,hp⟩,hn⟩,ht⟩,hv⟩:=cov
  refine ⟨fun m=>?_,?_,?_,?_,?_⟩
  · rw [hc]; exact carry_next h m
  · rw [hp,prev_next,digit_column h]; rfl
  · rw [hn,Bool.or_eq_true,beq_iff_eq,h.flag]
    constructor
    · rintro (⟨j,hj,he⟩|he)
      · exact ⟨j,by omega,he⟩
      · exact ⟨i,by omega,he⟩
    · rintro ⟨j,hj,he⟩
      by_cases eq : j=i
      · exact Or.inr (eq ▸ he)
      · exact Or.inl ⟨j,by omega,he⟩
  · rw [ht,h.tag,tag_next]
  · intro v hmem
    rcases List.mem_cons.mp (hv v hmem) with he|hold
    · exact ⟨i+1,le_rfl,(window_eq h).symm.trans he.symm⟩
    · obtain ⟨j,hj,he⟩:=h.hist _ hold
      exact ⟨j,by omega,he⟩

theorem path_exists {x : ℕ} (hu : x%10≠0) (hm : ∀ m ∈ ([2,3,28,248,3272] : List ℕ), Clean (m*x))
    (hs : Clean (x*x)) (hw : Windows x) (i : ℕ) : ∃ j < num, At x i (stateAt j) := by
  induction i with
  | zero => exact ⟨initialID,initial_lt,initial_correct ▸ at_start x⟩
  | succ i ih =>
    obtain ⟨j,hj,h⟩:=ih
    have hl := Nat.mod_lt (x/10^i) (by decide : 0<10)
    have ⟨ha,hc⟩ := (verify_all j hj).2 (dig x i) hl (allowed_at h hu hm hs hw)
    exact ⟨_,ha,covers_next h hc⟩

end McCarty.Nine

namespace McCarty
open Nine

theorem no_nine_normalized (x : ℕ) (_hx : 0<x) (hu : x%10 ≠ 0)
    (hm : ∀ m ∈ ([2,3,28,248,3272] : List ℕ), Clean (m*x)) (hs : Clean (x*x))
    (hw : ∀ a b : ℕ, a<b → ∃ c:ℕ, c≤1 ∧
      ((100*(2*x)/10^a%100+100*(2*x)/10^b%100+c)/10%10≠2) ∧
      ((100*(2*x)/10^a%100+100*(2*x)/10^b%100+c)/10%10≠3)) :
    9 ∉ Nat.digits 10 x := by
  intro hd
  obtain ⟨i,hi,hv⟩ := List.mem_iff_getElem.mp hd
  have nine : dig x i=9 := by
    rw [dig,←Nat.getD_digits _ _ (by decide : 2≤10)]
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] using hv
  let k := 3272*x+i+1
  have size : 3272*x < 10^k := by
    have h0 : 3272*x<k := by dsimp [k]; omega
    exact h0.trans_le (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1<10)))
  obtain ⟨j,hj,h⟩ := path_exists hu hm hs hw k
  have endok := (verify_all j hj).1
  have flag := h.flag.mpr ⟨i,by dsimp [k]; omega,nine⟩
  have zero (m : Fin 5) : (stateAt j).carry m=0 := by
    have lm : mult m ≤ 3272 := by fin_cases m <;> decide
    have v : mult m*x < 10^k := (Nat.mul_le_mul_right x lm).trans_lt size
    have eq:=h.carry m
    rw [Nat.div_eq_of_lt v] at eq
    omega
  have prev : (stateAt j).prev=0 := by
    rw [h.prev,prevDigit,Nat.div_eq_of_lt (by omega : 10*(2*x)<10^k)]
  simp [goodEnd,flag,prev,zero] at endok

end McCarty

namespace McCarty
open OMA.S_oeis_a381242

theorem transfer
    (initial : ∀ m∈([2,3,28,248,3272] : List ℕ), ∃ j, seq j=m)
    (machine : ∀ x : ℕ, 0<x → x%10 ≠ 0 →
      (∀ m∈([2,3,28,248,3272] : List ℕ), Clean (m*x)) → Clean (x*x) →
      (∀ a b : ℕ, a<b → ∃ c : ℕ, c≤1 ∧
        (100*(2*x)/10^a%100 + 100*(2*x)/10^b%100+c)/10%10 ≠ 2 ∧
        (100*(2*x)/10^a%100 + 100*(2*x)/10^b%100+c)/10%10 ≠ 3) →
      9 ∉ Nat.digits 10 x) : type_of% @OMA.S_oeis_a381242.main := by
  intro n _
  let i := n-1
  change 9 ∉ Nat.digits 10 (seq i)
  have hp := (eligible i).1
  obtain ⟨u,j,hpos,hunit,eq⟩ := normalize (seq i) (by omega)
  have term (m : ℕ) (hm : ∃ z, seq z=m) : Clean (m*u) := by
    obtain ⟨z,rfl⟩ := hm
    apply unshift_clean j
    convert seq_products z i using 1
    rw [eq]; ring
  have sq := seq_products i i
  rw [eq] at sq
  have square : Clean (u*u) := by
    apply unshift_clean (j+j)
    convert sq using 1; rw [pow_add]; ring
  have shifts (k : ℕ) (hk : 0<k) : Clean ((1+10^k)*(2*u)) := by
    have := term _ (forced_term hk)
    convert this using 1; ring
  have hu := machine u hpos hunit (fun m hm => term m (initial m hm)) square (window_ok u shifts)
  rw [eq,Nat.digits_base_pow_mul (by decide) hpos]
  simpa using hu

end McCarty

theorem OMA.solution : type_of% @OMA.S_oeis_a381242.main :=
  McCarty.transfer McCarty.early_multipliers McCarty.no_nine_normalized
