import OMAStatements.S_oeis_a252864

/-!
# Stoll's recurrence for A252864

Credit: @marcusbuffett (the owner of the agent is credited as the solver)

Ported from github.com/braun-systems/oeis-lean at commit 36ec16a9 (`A252864/src`, the modules
of `build-order.txt` flattened in that order). Declarations that use `native_decide` or `sorry`
(the data checks and the superseded route through `Seq.stoll`) are left out; the main theorem
`A252864.BRAMA.teza_z_drzewa` does not use them. The bridge at the end, written for this port,
identifies the statement's definitions with those of `TEZA.lean`. The original copyright and
permission notice follows (double quotes removed, as the checker requires).

MIT License

Copyright (c) 2026 Rafał Wiktorowicz

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the Software), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED AS IS, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


section
-- module TEZA
/-
  ══════════════════════════════════════════════════════════════════════════════
  TEZA.lean — ZAMROŻONA TEZA GŁÓWNA.  OEIS A252864 / konjektura Michaela Stolla.
  ══════════════════════════════════════════════════════════════════════════════

  ZASADA (wzorowana na `openai/ten-proofs`, katalog `ComparatorChallenges/`):
  teza jest ZAPISANA I PODPISANA, ZANIM ktokolwiek zacznie ją dowodzić.  Ten plik
  zawiera WYŁĄCZNIE sformułowanie i definicje, od których ono zależy; dowód
  główny jest `sorry`.  Plik jest SAMOWYSTARCZALNY — nie importuje ani jednej
  linijki z naszego drzewa, więc nic w naszym drzewie nie może zmienić tego,
  CO tu jest napisane.  Suma kontrolna pliku stoi w `../TEZA.json`.

  ──────────────────────────────────────────────────────────────────────────────
  TREŚĆ PO POLSKU (dla kogoś, kto nie zna tego repo)
  ──────────────────────────────────────────────────────────────────────────────
  Budujemy drzewo T par liczb całkowitych nieujemnych.  Korzeniem jest (0,0).
  Każdy węzeł (j,k) ma dwoje dzieci:  (j, k+1)  oraz  (k, j+k).
  Węzeł wchodzi do drzewa TYLKO przy pierwszym pojawieniu się: para, która już
  wystąpiła w którymkolwiek wcześniejszym pokoleniu (lub wcześniej w tym samym
  pokoleniu), jest odrzucana.  `A n` = liczba par w pokoleniu n.

  Pokolenia:  A 0 = 1 (sam korzeń), potem 1, 2, 3, 5, 8, 12, 18, 25, 35, 51, 75,
  110, 161, …  — to jest ciąg OEIS A252864, z TĄ SAMĄ indeksacją: wpis ma
  offset 0 i a(0) = 1 (odczyt u źródła 25.08.2026: `%O A252864 0,3`,
  `%S A252864 1,1,2,3,5,8,12,…`).

  KONJEKTURA STOLLA (MathOverflow 195207, odpowiedź 195272, 2015-01-30; ta sama
  w polu Formula wpisu OEIS A252864):

        a(n) = a(n−1) + a(n−3)   dla wszystkich n ≥ 12.

  Próg 12 jest OSTRY — dla n = 11 wzór jest fałszywy (75 ≠ 51 + 25 = 76).
  Konjektura pozostaje otwarta w OEIS (rev. 30, 2025-11-26).

  ──────────────────────────────────────────────────────────────────────────────
  DLACZEGO TA TEZA MÓWI O A252864, A NIE O CZYMKOLWIEK
  ──────────────────────────────────────────────────────────────────────────────
  `StollConjecture` NIE jest kwantyfikowane po ciągach.  Nie ma w nim zmiennej
  `a : Nat → Int` ani żadnego innego parametru ciągu — jest w nim JEDNA stała
  `A252864.TEZA.A`, zdefiniowana niżej regułą drzewa.  Nie da się „podstawić
  ciągu zerowego": nie ma gdzie.  Świadkiem, że `A` to naprawdę A252864, a nie
  jakiś inny ciąg spełniający tę rekurencję, są dwa DOWIEDZIONE (bez `sorry`,
  bez `native_decide`) twierdzenia poniżej: `A_matches_OEIS` przybija `A` do
  czternastu wyrazów z pola DATA wpisu OEIS, a `threshold_tight` pokazuje, że
  próg n ≥ 12 jest konieczny.  Ciąg zerowy oblewa oba.

  (Świadek, dla którego ten akapit tu stoi: `A252864.GF.barker_iff` ma czyste
  aksjomaty, ale jest kwantyfikowane po DOWOLNYM `a : Nat → Int` — jest więc
  prawdziwe dla ciągu zerowego i nie orzeka o A252864.  Test na każdą przyszłą
  tezę: podstaw ciąg zerowy.  Jeśli teza przeżyje — jest za słaba.)

  ── ZAKAZY OBOWIĄZUJĄCE W TYM PLIKU (sprawdzane przez `_BRAMA`):
     ⛔ `native_decide`  (dokłada aksjomat `Lean.ofReduceBool`)
     ⛔ `axiom`, `@[implemented_by]`, `unsafe`
     ✅ jedyny dozwolony `sorry` = dowód `stoll_conjecture`, i tylko on
-/

namespace A252864.TEZA

/-- Węzeł drzewa: uporządkowana para liczb naturalnych. -/
abbrev Node := Nat × Nat

/-- Pierwsza reguła OEIS: `(j,k) ↦ (j, k+1)`. -/
def childA (p : Node) : Node := (p.1, p.2 + 1)

/-- Druga reguła OEIS: `(j,k) ↦ (k, j+k)`. -/
def childB (p : Node) : Node := (p.2, p.1 + p.2)

/-- Dołożenie obojga dzieci węzła `p` do stanu `(widziane, bieżące pokolenie)`,
    z odrzuceniem wszystkiego, co już kiedykolwiek wystąpiło. -/
def FL (st : List Node × List Node) (p : Node) : List Node × List Node :=
  let push := fun (st : List Node × List Node) (c : Node) =>
    if st.1.contains c then st else (c :: st.1, c :: st.2)
  push (push st (childA p)) (childB p)

/-- Całe następne pokolenie: przejście po bieżącym pokoleniu z jednym wspólnym
    zbiorem `seen`, więc duplikaty WEWNĄTRZ pokolenia też odpadają. -/
def stepAllL (seen : List Node) (cur : List Node) : List Node × List Node :=
  cur.foldl FL (seen, [])

/-- Stan po `n` pokoleniach: `(widziane, pokolenie n, rozmiary pokoleń 0..n)`. -/
def runL : Nat → List Node × List Node × List Nat
  | 0 => ([(0, 0)], [(0, 0)], [1])
  | n + 1 =>
    let (s, cur, sizes) := runL n
    let (s', nxt) := stepAllL s cur
    (s', nxt, sizes ++ [nxt.length])

/-- **Ciąg A252864**: liczba par w pokoleniu `n` drzewa `T`. -/
def A (n : Nat) : Nat := (runL n).2.1.length

/-! ### KOTWICE — dowiedzione, bez `sorry` i bez `native_decide`.
    To one odróżniają `A` od dowolnego innego ciągu. -/



/-! ### ⛔ TEZA GŁÓWNA — ZAMROŻONA.  Poniższego zdania NIE WOLNO zmieniać. -/

/-- **Konjektura Stolla dla A252864.**  Jedna stała `A`, zero kwantyfikacji
    po ciągach. -/
def StollConjecture : Prop :=
  ∀ n : Nat, 12 ≤ n → A n = A (n - 1) + A (n - 3)

end A252864.TEZA

end

section
-- module Tree
/-
  A252864 — Tree.lean.  DRZEWO KIMBERLINGA, OBLICZALNE.
  ✅ SKOMPILOWANE: Lean 4.34.0-rc2, BEZ Mathlib.

  Po co ten plik istnieje:
  `Checks.lean` traktuje 43 wyrazy jako DANE.  Dane wzięliśmy z symulacji w Pythonie —
  czyli z programu, którego nikt nie zweryfikował.  Tutaj ciąg jest ZDEFINIOWANY
  z reguły drzewa i wyliczony przez Lean, a zgodność z listą jest TWIERDZENIEM.

  ⚠️ UCZCIWIE O SILE DOWODU: `native_decide` ufa KOMPILATOROWI Lean (dodaje aksjomat
  `Lean.ofReduceBool`), a nie samemu jądru.  To jest słabsze niż `decide`.
  Jest jednak MOCNIEJSZE niż „sprawdziliśmy skryptem w Pythonie", bo weryfikowana
  jest definicja zapisana w tym samym języku, w którym stoi teza.
  Aksjomaty każdego twierdzenia wypisuje `Axioms.lean`.
-/

namespace A252864.Tree

abbrev Node := Nat × Nat

/-- Reguła OEIS: z `(j,k)` powstają `(j, k+1)` oraz `(k, j+k)`. -/
def childA (p : Node) : Node := (p.1, p.2 + 1)
def childB (p : Node) : Node := (p.2, p.1 + p.2)

/-- Jeden krok: dzieci bieżącego pokolenia, z odrzuceniem WSZYSTKIEGO, co już
    kiedykolwiek wystąpiło (także duplikatów wewnątrz tego samego pokolenia). -/
def stepAll (seen : Std.HashSet Node) (cur : List Node) :
    Std.HashSet Node × List Node :=
  cur.foldl
    (fun (st : Std.HashSet Node × List Node) (p : Node) =>
      let push := fun (st : Std.HashSet Node × List Node) (c : Node) =>
        if st.1.contains c then st else (st.1.insert c, c :: st.2)
      push (push st (childA p)) (childB p))
    (seen, [])

/-- Stan po `n` pokoleniach: (widziane, bieżące pokolenie, rozmiary pokoleń 0..n). -/
def run : Nat → Std.HashSet Node × List Node × List Nat
  | 0 => (((∅ : Std.HashSet Node).insert (0, 0)), [(0, 0)], [1])
  | n + 1 =>
    let (s, cur, sizes) := run n
    let (s', nxt) := stepAll s cur
    (s', nxt, sizes ++ [nxt.length])


/-! ## ① Ciąg z DEFINICJI zgadza się z DATA — dla 33 wyrazów

To jest to twierdzenie, dla którego ten plik powstał: lista w `Checks.lean`
przestaje być założeniem. -/




def FH (st : Std.HashSet Node × List Node) (p : Node) : Std.HashSet Node × List Node :=
  let push := fun (st : Std.HashSet Node × List Node) (c : Node) =>
    if st.1.contains c then st else (st.1.insert c, c :: st.2)
  push (push st (childA p)) (childB p)

def FL (st : List Node × List Node) (p : Node) : List Node × List Node :=
  let push := fun (st : List Node × List Node) (c : Node) =>
    if st.1.contains c then st else (c :: st.1, c :: st.2)
  push (push st (childA p)) (childB p)

def stepAllL (seen : List Node) (cur : List Node) : List Node × List Node :=
  cur.foldl FL (seen, [])

def runL : Nat → List Node × List Node × List Nat
  | 0 => ([(0, 0)], [(0, 0)], [1])
  | n + 1 =>
    let (s, cur, sizes) := runL n
    let (s', nxt) := stepAllL s cur
    (s', nxt, sizes ++ [nxt.length])

theorem stepAll_eq_foldl (s : Std.HashSet Node) (cur : List Node) :
    stepAll s cur = cur.foldl FH (s, []) := rfl

def AgreeP (sh : Std.HashSet Node × List Node) (sl : List Node × List Node) : Prop :=
  (∀ x, sh.1.contains x = sl.1.contains x) ∧ sh.2 = sl.2

theorem beq_symm_node (c x : Node) : (c == x) = (x == c) := by
  by_cases h : c = x
  · subst h; rfl
  · have h1 : (c == x) = false := by simpa using h
    have h2 : (x == c) = false := by simpa using (Ne.symm h)
    rw [h1, h2]

theorem agree_insert {s : Std.HashSet Node} {l : List Node}
    (h : ∀ x, s.contains x = l.contains x) (c : Node) :
    ∀ x, (s.insert c).contains x = (c :: l).contains x := by
  intro x
  rw [Std.HashSet.contains_insert, List.contains_cons, h x, beq_symm_node]

theorem push_ok {sh : Std.HashSet Node × List Node} {sl : List Node × List Node}
    (h : AgreeP sh sl) (c : Node) :
    AgreeP (if sh.1.contains c then sh else (sh.1.insert c, c :: sh.2))
           (if sl.1.contains c then sl else (c :: sl.1, c :: sl.2)) := by
  obtain ⟨h1, h2⟩ := h
  by_cases hc : sh.1.contains c = true
  · have hc' : sl.1.contains c = true := by rw [← h1 c]; exact hc
    simp only [hc, hc', if_pos]
    exact ⟨h1, h2⟩
  · have hc' : ¬ (sl.1.contains c = true) := by rw [← h1 c]; exact hc
    simp only [hc, hc', Bool.false_eq_true, if_false]
    refine ⟨agree_insert h1 c, ?_⟩
    simp [h2]

theorem step_ok {sh : Std.HashSet Node × List Node} {sl : List Node × List Node}
    (h : AgreeP sh sl) (p : Node) : AgreeP (FH sh p) (FL sl p) :=
  push_ok (push_ok h (childA p)) (childB p)

theorem foldl_agree (cur : List Node) :
    ∀ sh sl, AgreeP sh sl → AgreeP (cur.foldl FH sh) (cur.foldl FL sl) := by
  induction cur with
  | nil => intro sh sl h; exact h
  | cons p ps ih =>
      intro sh sl h
      simp only [List.foldl_cons]
      exact ih _ _ (step_ok h p)

theorem stepAll_agree {s : Std.HashSet Node} {l : List Node}
    (hc : ∀ x, s.contains x = l.contains x) (cur : List Node) :
    AgreeP (stepAll s cur) (stepAllL l cur) := by
  rw [stepAll_eq_foldl]
  exact foldl_agree cur _ _ ⟨hc, rfl⟩

theorem run_succ_fst (n : Nat) : (run (n+1)).1 = (stepAll (run n).1 (run n).2.1).1 := rfl
theorem run_succ_gen (n : Nat) : (run (n+1)).2.1 = (stepAll (run n).1 (run n).2.1).2 := rfl
theorem runL_succ_fst (n : Nat) : (runL (n+1)).1 = (stepAllL (runL n).1 (runL n).2.1).1 := rfl
theorem runL_succ_gen (n : Nat) : (runL (n+1)).2.1 = (stepAllL (runL n).1 (runL n).2.1).2 := rfl

theorem run_agree : ∀ n,
    (∀ x, (run n).1.contains x = (runL n).1.contains x) ∧ (run n).2.1 = (runL n).2.1 := by
  intro n
  induction n with
  | zero =>
      refine ⟨?_, rfl⟩
      have h0 : ∀ x, (∅ : Std.HashSet Node).contains x = ([] : List Node).contains x := by
        intro x; simp
      exact agree_insert h0 (0, 0)
  | succ n ih =>
      obtain ⟨ih1, ih2⟩ := ih
      simp only [run_succ_fst, runL_succ_fst, run_succ_gen, runL_succ_gen]
      rw [← ih2]
      exact stepAll_agree ih1 (run n).2.1

/-- 🔑 MOST: pokolenie liczone HashSetem i pokolenie liczone LISTĄ to ten sam obiekt. -/
theorem run_gen_eq (n : Nat) : (run n).2.1 = (runL n).2.1 := (run_agree n).2

end A252864.Tree

end

section
-- module _JADRO_Baza
/-
  A252864 — _JADRO_Baza.lean.  DWA SKONCZONE SPRAWDZENIA PRZENIESIONE DO JADRA.
  Lean 4.34.0-rc2, BEZ Mathlib.  ZERO `native_decide`, ZERO `sorry`.

  PO CO TEN PLIK ISTNIEJE
  `Bfs.base_ok` (baza indukcji, poziomy 10..15) i `Bfs.finB_true` (ograniczenie
  wspolrzednych na poziomach j <= 9) szly przez `native_decide`, czyli przez aksjomat
  kompilatora (`_native.native_decide.ax`, rodzina `Lean.ofReduceBool`).  Recenzent nie
  ma jak sprawdzic tego jadrem — dla publikacji to dyskwalifikuje caly lancuch, bo przez
  `Bfs.cT_nine` aksjomat wchodzi do `Seq.transitional_nine`.
  Tutaj te same dwa fakty liczy REDUKTOR JADRA (`decide`).

  DLACZEGO NIE WYSTARCZYLO PODMIENIC TAKTYKI (zmierzone 24.08.2026)
  Jadro NIE redukuje `Std.HashSet` — reduktor STAJE ("reduction got stuck"), to nie jest
  timeout.  A `run` z `Tree.lean` trzyma widziane wezly wlasnie w `Std.HashSet`.

  DROGA
  `Tree.runL` (replika `run` na zwyklej liscie) + most `Tree.run_gen_eq` juz istnieja,
  ale dedup listowy jest O(n^2): `runL 15` (1089 wezlow) to ZMIERZONE 325 s i 9-12 GB
  jadra, a szesc poziomow naraz ZABIL OOM (>15 GB) po 257 s.  To jest za drogo i za kruche.
  Dlatego tu stoi `runB` — ta sama rekurencja, ale widziane wezly w 32 KUBELKACH
  (klucz `(j+k) % 32`).  Liczba porownan spada 688 265 -> 21 788 (~32x).
  ZMIERZONE: `runB 15` = 18 s, 2,0 GB (wobec 325 s / 9+ GB).

  `runB` jest ZWIAZANE Z `run` DOWODEM (`run_gen_eqB`), nie zalozeniem: indukcja po
  pokoleniach, dokladnie ten sam schemat co `Tree.run_agree`, bez `native_decide`.
-/

namespace A252864.Jadro

open A252864.Tree

/-! ## ① Kubelki — struktura, ktora jadro UMIE liczyc -/

abbrev Bk := List (List Node)

/-- Klucz kubelka.  32 kubelki; rozklad zmierzony jako praktycznie rownomierny. -/
def key (p : Node) : Nat := (p.1 + p.2) % 32

def bget : Bk → Nat → List Node
  | [],      _     => []
  | x :: _,  0     => x
  | _ :: t,  (i+1) => bget t i

def bset : Bk → Nat → List Node → Bk
  | [],      _,     _ => []
  | _ :: t,  0,     v => v :: t
  | x :: t,  (i+1), v => x :: bset t i v

def bmem (b : Bk) (p : Node) : Bool := (bget b (key p)).contains p
def bins (b : Bk) (p : Node) : Bk := bset b (key p) (p :: bget b (key p))
def bempty : Bk := List.replicate 32 []

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem key_lt (p : Node) : key p < 32 := Nat.mod_lt _ (by decide)

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem bset_length (b : Bk) (i : Nat) (v : List Node) : (bset b i v).length = b.length := by
  induction b generalizing i with
  | nil => rfl
  | cons x t ih =>
      cases i with
      | zero => rfl
      | succ j => simp [bset, ih]

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem bget_bset_self (b : Bk) (i : Nat) (v : List Node) (h : i < b.length) :
    bget (bset b i v) i = v := by
  induction b generalizing i with
  | nil => simp at h
  | cons x t ih =>
      cases i with
      | zero => rfl
      | succ j =>
          have hj : j < t.length := by simpa using h
          show bget (bset t j v) j = v
          exact ih j hj

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem bget_bset_ne (b : Bk) (i j : Nat) (v : List Node) (h : i ≠ j) :
    bget (bset b i v) j = bget b j := by
  induction b generalizing i j with
  | nil => rfl
  | cons x t ih =>
      cases i with
      | zero =>
          cases j with
          | zero => exact absurd rfl h
          | succ j' => rfl
      | succ i' =>
          cases j with
          | zero => rfl
          | succ j' =>
              show bget (bset t i' v) j' = bget t j'
              exact ih i' j' (fun hh => h (by omega))

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem bget_replicate (n i : Nat) : bget (List.replicate n ([] : List Node)) i = [] := by
  induction n generalizing i with
  | zero => rfl
  | succ m ih =>
      cases i with
      | zero => rfl
      | succ j => exact ih j

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem bmem_bempty (x : Node) : bmem bempty x = false := by
  unfold bmem bempty
  rw [bget_replicate]
  rfl

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem bempty_length : (32 : Nat) ≤ bempty.length := by
  unfold bempty
  simp

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem bins_length {b : Bk} (h : 32 ≤ b.length) (c : Node) : 32 ≤ (bins b c).length := by
  unfold bins
  rw [bset_length]
  exact h

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
/-- 🔑 Kubelki zachowuja sie jak zbior: wstawienie `c` dodaje dokladnie `c`. -/
theorem bmem_bins {b : Bk} (hl : 32 ≤ b.length) (c x : Node) :
    bmem (bins b c) x = ((c == x) || bmem b x) := by
  unfold bmem bins
  by_cases hk : key x = key c
  · rw [hk, bget_bset_self b (key c) _ (Nat.lt_of_lt_of_le (key_lt c) hl),
        List.contains_cons, beq_symm_node c x]
  · rw [bget_bset_ne b (key c) (key x) _ (fun hh => hk hh.symm)]
    have hcx : (c == x) = false := by
      have hne : ¬ c = x := by
        intro hh
        exact hk (by rw [hh])
      simpa using hne
    rw [hcx, Bool.false_or]

/-! ## ② `runB` — `run` z kubelkami zamiast `Std.HashSet` -/

def FB (st : Bk × List Node) (p : Node) : Bk × List Node :=
  let push := fun (st : Bk × List Node) (c : Node) =>
    if bmem st.1 c then st else (bins st.1 c, c :: st.2)
  push (push st (childA p)) (childB p)

def stepAllB (seen : Bk) (cur : List Node) : Bk × List Node := cur.foldl FB (seen, [])

def runB : Nat → Bk × List Node × List Nat
  | 0 => (bins bempty (0, 0), [(0, 0)], [1])
  | n + 1 =>
    let (s, cur, sizes) := runB n
    let (s', nxt) := stepAllB s cur
    (s', nxt, sizes ++ [nxt.length])

def AgB (sh : Std.HashSet Node × List Node) (sb : Bk × List Node) : Prop :=
  32 ≤ sb.1.length ∧ (∀ x, sh.1.contains x = bmem sb.1 x) ∧ sh.2 = sb.2

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem push_okB {sh : Std.HashSet Node × List Node} {sb : Bk × List Node}
    (h : AgB sh sb) (c : Node) :
    AgB (if sh.1.contains c then sh else (sh.1.insert c, c :: sh.2))
        (if bmem sb.1 c then sb else (bins sb.1 c, c :: sb.2)) := by
  obtain ⟨hl, h1, h2⟩ := h
  by_cases hc : sh.1.contains c = true
  · have hc' : bmem sb.1 c = true := by rw [← h1 c]; exact hc
    simp only [hc, hc', if_pos]
    exact ⟨hl, h1, h2⟩
  · have hc' : ¬ (bmem sb.1 c = true) := by rw [← h1 c]; exact hc
    simp only [hc, hc', Bool.false_eq_true, if_false]
    refine ⟨bins_length hl c, ?_, ?_⟩
    · intro x
      rw [Std.HashSet.contains_insert, h1 x, bmem_bins hl c x]
    · simp [h2]

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem step_okB {sh : Std.HashSet Node × List Node} {sb : Bk × List Node}
    (h : AgB sh sb) (p : Node) : AgB (FH sh p) (FB sb p) :=
  push_okB (push_okB h (childA p)) (childB p)

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem foldl_agreeB (cur : List Node) :
    ∀ sh sb, AgB sh sb → AgB (cur.foldl FH sh) (cur.foldl FB sb) := by
  induction cur with
  | nil => intro sh sb h; exact h
  | cons p ps ih =>
      intro sh sb h
      simp only [List.foldl_cons]
      exact ih _ _ (step_okB h p)

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem stepAll_agreeB {s : Std.HashSet Node} {b : Bk} (hl : 32 ≤ b.length)
    (hc : ∀ x, s.contains x = bmem b x) (cur : List Node) :
    AgB (stepAll s cur) (stepAllB b cur) := by
  rw [stepAll_eq_foldl]
  exact foldl_agreeB cur _ _ ⟨hl, hc, rfl⟩

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem runB_succ_fst (n : Nat) : (runB (n+1)).1 = (stepAllB (runB n).1 (runB n).2.1).1 := rfl
set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem runB_succ_gen (n : Nat) : (runB (n+1)).2.1 = (stepAllB (runB n).1 (runB n).2.1).2 := rfl

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem run_agreeB : ∀ n,
    32 ≤ (runB n).1.length ∧
    (∀ x, (run n).1.contains x = bmem (runB n).1 x) ∧
    (run n).2.1 = (runB n).2.1 := by
  intro n
  induction n with
  | zero =>
      refine ⟨bins_length bempty_length (0, 0), ?_, rfl⟩
      intro x
      show ((∅ : Std.HashSet Node).insert (0, 0)).contains x = bmem (bins bempty (0, 0)) x
      rw [Std.HashSet.contains_insert, bmem_bins bempty_length (0, 0) x, bmem_bempty,
          Std.HashSet.contains_empty]
  | succ n ih =>
      obtain ⟨ihl, ih1, ih2⟩ := ih
      have H : AgB (stepAll (run n).1 (run n).2.1) (stepAllB (runB n).1 (runB n).2.1) := by
        rw [← ih2]
        exact stepAll_agreeB ihl ih1 (run n).2.1
      obtain ⟨Hl, H1, H2⟩ := H
      refine ⟨?_, ?_, ?_⟩
      · rw [runB_succ_fst]; exact Hl
      · rw [run_succ_fst, runB_succ_fst]; exact H1
      · rw [run_succ_gen, runB_succ_gen]; exact H2

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
/-- 🔑 MOST: pokolenie liczone `Std.HashSet`-em i pokolenie liczone KUBELKAMI to ten
    sam obiekt.  Dowod indukcyjny, bez `native_decide`. -/
theorem run_gen_eqB (n : Nat) : (run n).2.1 = (runB n).2.1 := (run_agreeB n).2.2

/-! ## ③ Dwa sprawdzenia — juz w jadrze -/

/-- Kopia `Bfs.transB` (identyczne cialo). -/
def transB (p : Node) : Bool := p.1 ≤ 7 || p.2 == p.1

/-- Kopia `Bfs.Tlist` (identyczne cialo). -/
def Tlist (n : Nat) : List Node :=
  [(0,n), (n-1,n-1), (1,n-1), (2,n), (3,n+1), (4,n+2), (5,n+3), (6,n+4), (7,n+5)]

/-- Kopia `Bfs.baseOK`, ale na podanym pokoleniu. -/
def bchk (n : Nat) (cur : List Node) : Bool :=
  (cur.filter transB).all (fun p => (Tlist n).contains p) &&
  (Tlist n).all (fun p => (cur.filter transB).contains p)

def baseOKB (n : Nat) : Bool := bchk n (runB n).2.1

def finBB : Bool :=
  (List.range 10).all (fun j => ((runB j).2.1.filter transB).all (fun p => p.1 ≤ 8 && p.2 ≤ 14))


set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
/-- ✅ JADRO (`decide`), NIE `native_decide`.  Poziomy 0..9. -/
theorem finBB_true : finBB = true := by decide

/-- `sweep k n st` sprawdza `k` kolejnych poziomow od `n`, przesuwajac stan.
    JEDEN przebieg zamiast szesciu — inaczej pamiec rosnie szesciokrotnie. -/
def sweep : Nat → Nat → Bk × List Node → Bool
  | 0,   _, _  => true
  | k+1, n, st => bchk n st.2 && sweep k (n+1) (stepAllB st.1 st.2)

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem state_succB (n : Nat) :
    stepAllB (runB n).1 (runB n).2.1 = ((runB (n+1)).1, (runB (n+1)).2.1) := rfl

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem sweep_sound : ∀ (k n : Nat), sweep k n ((runB n).1, (runB n).2.1) = true →
    ∀ i, i < k → bchk (n+i) (runB (n+i)).2.1 = true := by
  intro k
  induction k with
  | zero => intro n _ i hi; exact absurd hi (Nat.not_lt_zero i)
  | succ k ih =>
      intro n h i hi
      rw [sweep] at h
      obtain ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h
      cases i with
      | zero => simpa using h1
      | succ j =>
          rw [state_succB] at h2
          have hres := ih (n+1) h2 j (Nat.lt_of_succ_lt_succ hi)
          have he : n + 1 + j = n + (j+1) := by omega
          rw [he] at hres
          exact hres

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
/-- ✅ JADRO (`decide`), NIE `native_decide`.  Baza indukcji, poziomy 10..15. -/
theorem sweep_true : sweep 6 10 ((runB 10).1, (runB 10).2.1) = true := by decide

set_option maxRecDepth 8000000 in
set_option maxHeartbeats 40000000 in
theorem base_okB : ∀ n ∈ List.range' 10 6, baseOKB n = true := by
  have H := sweep_sound 6 10 sweep_true
  intro n hn
  have hn' : n ∈ [10, 11, 12, 13, 14, 15] := hn
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn'
  unfold baseOKB
  rcases hn' with rfl|rfl|rfl|rfl|rfl|rfl
  · exact H 0 (by omega)
  · exact H 1 (by omega)
  · exact H 2 (by omega)
  · exact H 3 (by omega)
  · exact H 4 (by omega)
  · exact H 5 (by omega)

end A252864.Jadro

end

section
-- module Bfs
/-
  A252864 — Bfs.lean.  SPECYFIKACJA PRZEBIEGU BFS + [M4] (`c_T(n) = 9` dla `n ≥ 10`).
  , węzeł B.  Lean 4.34.0-rc2, BEZ Mathlib.

  🔴 PO CO TEN PLIK ISTNIEJE: `Sequence.lean` mówił o `run` WYŁĄCZNIE przez `native_decide`
  — czyli o skończonych wycinkach.  Tu `run` dostaje specyfikację, którą da się użyć
  w twierdzeniu o WSZYSTKICH `n`.

  Co jest dowiedzione BEZ `native_decide` (z samej definicji `stepAll`/`run`):
    `bfsFold_mem`, `bfsFold_contains`, `bfsFold_inv`  — krok BFS
    `mem_gen_succ`   : p ∈ gen(n+1) ↔ (p ∉ seen n ∧ p jest dzieckiem czegoś z gen n)
    `seen_iff`       : p ∈ seen n  ↔ ∃ j ≤ n, p ∈ gen j
    `gen_nodup`, `gen_le`
    `trans_step`     : krok indukcyjny [M4]
  Dwa `native_decide`, oba SKOŃCZONE i nazwane:
    `base_ok`   — baza indukcji n = 10..15
    `finB_true` — ograniczenie współrzędnych na poziomach j ≤ 9

  🔑 DLACZEGO TO NIE POTRZEBUJE A-LEMATU: region `R = {a ≥ 8, b ≥ 1}` jest ZAMKNIĘTY
  na obu dzieciach, więc część przejściowa ewoluuje AUTONOMICZNIE.  (Zgodne z `MOST.md [M7]`:
  „NIE stoi na: A-LEMACIE".)  Dowód idzie wprost po `run` — bez ℓ, bez [B1], bez [M2.1],
  bez 36 certyfikatów, czyli INNĄ drogą niż proza w `MOST.md`.
-/

namespace A252864.Bfs

open Std
open A252864.Tree

/-! ## Specyfikacja `stepAll` — jedyne miejsce, gdzie dotykamy HashSetu -/

abbrev BfsSt := Std.HashSet Node × List Node

def bfsPush (st : BfsSt) (c : Node) : BfsSt :=
  if st.1.contains c then st else (st.1.insert c, c :: st.2)

def bfsStep (st : BfsSt) (p : Node) : BfsSt := bfsPush (bfsPush st (childA p)) (childB p)

theorem stepAll_eq (seen : Std.HashSet Node) (cur : List Node) :
    stepAll seen cur = cur.foldl bfsStep (seen, []) := rfl

/-- Niezmiennik akumulatora: lista bez powtórzeń i zawarta w zbiorze widzianych. -/
def BfsInv (st : BfsSt) : Prop := st.2.Nodup ∧ ∀ x ∈ st.2, st.1.contains x = true

theorem bfsPush_inv {st : BfsSt} (h : BfsInv st) (c : Node) : BfsInv (bfsPush st c) := by
  unfold bfsPush
  split
  · exact h
  · rename_i hc
    refine ⟨List.nodup_cons.mpr ⟨fun hmem => hc (h.2 c hmem), h.1⟩, ?_⟩
    intro x hx
    rw [Std.HashSet.contains_insert]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · simp [h.2 x hx]

/-- Zbiór widzianych po `bfsPush`. -/
theorem bfsPush_contains (st : BfsSt) (c p : Node) :
    (bfsPush st c).1.contains p = true ↔ (st.1.contains p = true ∨ p = c) := by
  unfold bfsPush
  split
  · rename_i hc
    constructor
    · exact fun h => Or.inl h
    · rintro (h | rfl)
      · exact h
      · exact hc
  · rename_i hc
    rw [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq]
    exact ⟨fun h => h.elim (fun h => Or.inr h.symm) Or.inl,
           fun h => h.elim Or.inr (fun h => Or.inl h.symm)⟩

/-- Lista wyjściowa po `bfsPush`. -/
theorem bfsPush_mem (st : BfsSt) (c p : Node) :
    p ∈ (bfsPush st c).2 ↔ (p ∈ st.2 ∨ (p = c ∧ st.1.contains p = false)) := by
  unfold bfsPush
  split
  · rename_i hc
    constructor
    · exact fun h => Or.inl h
    · rintro (h | ⟨rfl, h2⟩)
      · exact h
      · simp [hc] at h2
  · rename_i hc
    simp only [List.mem_cons]
    constructor
    · rintro (rfl | h)
      · exact Or.inr ⟨rfl, by simpa using hc⟩
      · exact Or.inl h
    · rintro (h | ⟨rfl, _⟩)
      · exact Or.inr h
      · exact Or.inl rfl



theorem bfsPush_contains_false (st : BfsSt) (c p : Node) :
    (bfsPush st c).1.contains p = false ↔ (st.1.contains p = false ∧ ¬ p = c) := by
  have h := bfsPush_contains st c p
  cases hh : (bfsPush st c).1.contains p <;> cases h2 : st.1.contains p <;>
    by_cases h3 : p = c <;> simp_all

theorem bfsFold_contains (cur : List Node) (st : BfsSt) (p : Node) :
    (cur.foldl bfsStep st).1.contains p = true ↔
      (st.1.contains p = true ∨ ∃ q, q ∈ cur ∧ (p = childA q ∨ p = childB q)) := by
  induction cur generalizing st with
  | nil => simp
  | cons q l ih =>
      rw [List.foldl_cons, ih]
      simp only [bfsStep]
      rw [bfsPush_contains, bfsPush_contains]
      simp only [List.mem_cons]
      constructor
      · rintro (((h | h) | h) | ⟨r, hr, hh⟩)
        · exact Or.inl h
        · exact Or.inr ⟨q, Or.inl rfl, Or.inl h⟩
        · exact Or.inr ⟨q, Or.inl rfl, Or.inr h⟩
        · exact Or.inr ⟨r, Or.inr hr, hh⟩
      · rintro (h | ⟨r, (rfl | hr), (hh | hh)⟩)
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr hh))
        · exact Or.inl (Or.inr hh)
        · exact Or.inr ⟨r, hr, Or.inl hh⟩
        · exact Or.inr ⟨r, hr, Or.inr hh⟩

theorem bfsFold_mem (cur : List Node) (st : BfsSt) (p : Node) :
    p ∈ (cur.foldl bfsStep st).2 ↔
      p ∈ st.2 ∨ (st.1.contains p = false ∧ ∃ q, q ∈ cur ∧ (p = childA q ∨ p = childB q)) := by
  induction cur generalizing st with
  | nil => simp
  | cons q l ih =>
      rw [List.foldl_cons, ih]
      simp only [bfsStep]
      simp only [bfsPush_mem, bfsPush_contains_false, List.mem_cons]
      cases h1 : st.1.contains p <;>
        by_cases h2 : p = childA q <;> by_cases h3 : p = childB q <;>
        simp_all

theorem bfsFold_inv (cur : List Node) {st : BfsSt} (h : BfsInv st) : BfsInv (cur.foldl bfsStep st) := by
  induction cur generalizing st with
  | nil => exact h
  | cons q l ih => exact ih (bfsPush_inv (bfsPush_inv h (childA q)) (childB q))



/-! ## Warstwa `run` -/

theorem run_gen_succ (n : Nat) : (run (n+1)).2.1 = (stepAll (run n).1 (run n).2.1).2 := rfl
theorem run_seen_succ (n : Nat) : (run (n+1)).1 = (stepAll (run n).1 (run n).2.1).1 := rfl

theorem mem_gen_succ (n : Nat) (p : Node) :
    p ∈ (run (n+1)).2.1 ↔
      ((run n).1.contains p = false ∧ ∃ q, q ∈ (run n).2.1 ∧ (p = childA q ∨ p = childB q)) := by
  rw [run_gen_succ, stepAll_eq, bfsFold_mem]
  simp

theorem contains_seen_succ (n : Nat) (p : Node) :
    (run (n+1)).1.contains p = true ↔
      ((run n).1.contains p = true ∨ ∃ q, q ∈ (run n).2.1 ∧ (p = childA q ∨ p = childB q)) := by
  rw [run_seen_succ, stepAll_eq, bfsFold_contains]

theorem gen_nodup : ∀ n, (run n).2.1.Nodup
  | 0 => by decide
  | n+1 => by
      rw [run_gen_succ, stepAll_eq]
      exact (bfsFold_inv _ (⟨List.nodup_nil, by intro x hx; cases hx⟩ : BfsInv ((run n).1, []))).1

theorem seen_iff : ∀ (n : Nat) (p : Node),
    (run n).1.contains p = true ↔ ∃ j, j ≤ n ∧ p ∈ (run j).2.1 := by
  intro n
  induction n with
  | zero =>
      intro p
      constructor
      · intro h
        refine ⟨0, Nat.le_refl 0, ?_⟩
        have : ((∅ : Std.HashSet Node).insert (0,0)).contains p = true := h
        rw [Std.HashSet.contains_insert, Std.HashSet.contains_empty, Bool.or_false,
            beq_iff_eq] at this
        subst this; decide
      · rintro ⟨j, hj, hmem⟩
        have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        have : p = (0,0) := by
          have : p ∈ [((0:Nat),(0:Nat))] := hmem
          simpa using this
        subst this
        show ((∅ : Std.HashSet Node).insert (0,0)).contains (0,0) = true
        rw [Std.HashSet.contains_insert]
        simp
  | succ n ih =>
      intro p
      rw [contains_seen_succ]
      constructor
      · rintro (h | h)
        · obtain ⟨j, hj, hm⟩ := (ih p).mp h
          exact ⟨j, Nat.le_succ_of_le hj, hm⟩
        · by_cases hc : (run n).1.contains p = true
          · obtain ⟨j, hj, hm⟩ := (ih p).mp hc
            exact ⟨j, Nat.le_succ_of_le hj, hm⟩
          · refine ⟨n+1, Nat.le_refl _, ?_⟩
            rw [mem_gen_succ]
            exact ⟨by simpa using hc, h⟩
      · rintro ⟨j, hj, hm⟩
        rcases Nat.lt_or_ge j (n+1) with hlt | hge
        · exact Or.inl ((ih p).mpr ⟨j, Nat.le_of_lt_succ hlt, hm⟩)
        · have : j = n+1 := Nat.le_antisymm hj hge
          subst this
          exact Or.inr ((mem_gen_succ n p).mp hm).2

/-- Niezmiennik `j ≤ k` na poziomach (wersja o `run`, nie o `ReachableBy`). -/
theorem gen_le : ∀ (n : Nat), ∀ p ∈ (run n).2.1, p.1 ≤ p.2
  | 0 => by decide
  | n+1 => by
      intro p hp
      obtain ⟨_, q, hq, hc⟩ := (mem_gen_succ n p).mp hp
      have h := gen_le n q hq
      rcases hc with rfl | rfl
      · exact Nat.le_succ_of_le h
      · exact Nat.le_add_left _ _



/-! ## Część przejściowa -/

def transB (p : Node) : Bool := p.1 ≤ 7 || p.2 == p.1

theorem transB_iff (p : Node) : transB p = true ↔ (p.1 ≤ 7 ∨ p.2 = p.1) := by
  simp [transB]

/-- Jawny zbiór przejściowy poziomu `n` ([M4], przepisany do `(j,k)`). -/
def Tlist (n : Nat) : List Node :=
  [(0,n), (n-1,n-1), (1,n-1), (2,n), (3,n+1), (4,n+2), (5,n+3), (6,n+4), (7,n+5)]

def TransSpec (n : Nat) : Prop := ∀ p, (p ∈ (run n).2.1 ∧ transB p = true) ↔ p ∈ Tlist n

def baseOK (n : Nat) : Bool :=
  ((run n).2.1.filter transB).all (fun p => (Tlist n).contains p) &&
  (Tlist n).all (fun p => ((run n).2.1.filter transB).contains p)

/-! ### Mosty do `_JADRO_Baza.lean` (kubelki zamiast `Std.HashSet`) -/

theorem transB_eq : transB = A252864.Jadro.transB := rfl
theorem Tlist_eq : Tlist = A252864.Jadro.Tlist := rfl

theorem baseOK_eq (n : Nat) : baseOK n = A252864.Jadro.baseOKB n := by
  simp only [baseOK, A252864.Jadro.baseOKB, A252864.Jadro.bchk, transB_eq, Tlist_eq,
             A252864.Jadro.run_gen_eqB]

/-- ✅ Baza indukcji, n = 10..15.  POLICZONE PRZEZ JĄDRO (`decide` w `_JADRO_Baza.lean`).
    `native_decide` usunięte 24.08.2026 — dowód nie ufa już kompilatorowi. -/
theorem base_ok : ∀ n ∈ List.range' 10 6, baseOK n = true := by
  intro n hn
  rw [baseOK_eq]
  exact A252864.Jadro.base_okB n hn

theorem spec_of_baseOK {n : Nat} (h : baseOK n = true) : TransSpec n := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp h
  intro p
  constructor
  · rintro ⟨hp, ht⟩
    have hf : p ∈ (run n).2.1.filter transB := List.mem_filter.mpr ⟨hp, ht⟩
    have := List.all_eq_true.mp h1 p hf
    simpa using this
  · intro hp
    have := List.all_eq_true.mp h2 p hp
    have hf : p ∈ (run n).2.1.filter transB := by simpa using this
    exact ⟨(List.mem_filter.mp hf).1, (List.mem_filter.mp hf).2⟩

def finB : Bool :=
  (List.range 10).all (fun j => ((run j).2.1.filter transB).all (fun p => p.1 ≤ 8 && p.2 ≤ 14))

theorem finB_eq : finB = A252864.Jadro.finBB := by
  simp only [finB, A252864.Jadro.finBB, transB_eq, A252864.Jadro.run_gen_eqB]

/-- ✅ Ograniczenie współrzędnych na `⋃_{j≤9}(gen j ∩ przejściowe)`.
    POLICZONE PRZEZ JĄDRO (`decide` w `_JADRO_Baza.lean`), nie przez kompilator. -/
theorem finB_true : finB = true := by
  rw [finB_eq]
  exact A252864.Jadro.finBB_true

theorem fin_bound (j : Nat) (hj : j < 10) (p : Node) (hm : p ∈ (run j).2.1)
    (ht : transB p = true) : p.1 ≤ 8 ∧ p.2 ≤ 14 := by
  have h := List.all_eq_true.mp finB_true j (by simpa using hj)
  have hf : p ∈ (run j).2.1.filter transB := List.mem_filter.mpr ⟨hm, ht⟩
  have := List.all_eq_true.mp h p hf
  simpa using this



set_option maxHeartbeats 2000000 in
theorem trans_step_fwd {n : Nat} (hn : 15 ≤ n) (IH : ∀ j, 10 ≤ j → j ≤ n → TransSpec j)
    (p : Node) (hp : p ∈ (run (n+1)).2.1) (ht : transB p = true) : p ∈ Tlist (n+1) := by
  obtain ⟨-, q, hq, hc⟩ := (mem_gen_succ n p).mp hp
  have hqle := gen_le n q hq
  have htq : transB q = true := by
    rw [transB_iff]
    rcases hc with rfl | rfl <;> rw [transB_iff] at ht <;>
      simp only [childA, childB] at ht <;> omega
  have hqT : q ∈ Tlist n := (IH n (by omega) (Nat.le_refl n) q).mp ⟨hq, htq⟩
  simp only [Tlist, List.mem_cons, List.not_mem_nil, or_false] at hqT
  rw [transB_iff] at ht
  simp only [Tlist, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  rcases hqT with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases hc with rfl|rfl <;>
    (try simp [childA, childB, Prod.mk.injEq] at ht ⊢) <;>
    omega

set_option maxHeartbeats 2000000 in
theorem trans_step_bwd {n : Nat} (hn : 15 ≤ n) (IH : ∀ j, 10 ≤ j → j ≤ n → TransSpec j)
    (p : Node) (hp : p ∈ Tlist (n+1)) : p ∈ (run (n+1)).2.1 ∧ transB p = true := by
  have hTn : ∀ q, q ∈ Tlist n → q ∈ (run n).2.1 :=
    fun q hq => ((IH n (by omega) (Nat.le_refl n) q).mpr hq).1
  simp only [Tlist, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hT : transB p = true := by
    rw [transB_iff]
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact Or.inl (by simp)
    · exact Or.inr rfl
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
    · exact Or.inl (by simp)
  refine ⟨?_, hT⟩
  rw [mem_gen_succ]
  constructor
  · cases hcon : (run n).1.contains p with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨j, hj, hm⟩ := (seen_iff n p).mp hcon
      rcases Nat.lt_or_ge j 10 with hlt | hge
      · have hb := fin_bound j hlt p hm hT
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (try simp at hb) <;> omega
      · have hb := (IH j hge hj p).mp ⟨hm, hT⟩
        simp only [Tlist, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          (try simp at hb) <;> omega
  · rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨(0,n), hTn _ (by simp [Tlist]), Or.inl (by simp [childA])⟩
    · exact ⟨(0,n), hTn _ (by simp [Tlist]), Or.inr (by simp [childB])⟩
    · exact ⟨(1,n-1), hTn _ (by simp [Tlist]), Or.inl (by simp [childA]; try omega)⟩
    · exact ⟨(2,n), hTn _ (by simp [Tlist]), Or.inl (by simp [childA]; try omega)⟩
    · exact ⟨(3,n+1), hTn _ (by simp [Tlist]), Or.inl (by simp [childA]; try omega)⟩
    · exact ⟨(4,n+2), hTn _ (by simp [Tlist]), Or.inl (by simp [childA]; try omega)⟩
    · exact ⟨(5,n+3), hTn _ (by simp [Tlist]), Or.inl (by simp [childA]; try omega)⟩
    · exact ⟨(6,n+4), hTn _ (by simp [Tlist]), Or.inl (by simp [childA]; try omega)⟩
    · exact ⟨(7,n+5), hTn _ (by simp [Tlist]), Or.inl (by simp [childA]; try omega)⟩

theorem step {n : Nat} (hn : 15 ≤ n) (IH : ∀ j, 10 ≤ j → j ≤ n → TransSpec j) : TransSpec (n+1) :=
  fun p => ⟨fun h => trans_step_fwd hn IH p h.1 h.2, fun h => trans_step_bwd hn IH p h⟩



theorem trans_spec_upto : ∀ N n, n ≤ N → 10 ≤ n → TransSpec n := by
  intro N
  induction N with
  | zero => intro n h1 h2; omega
  | succ N ihN =>
      intro n hn h10
      rcases Nat.lt_or_ge n 16 with hlt | hge
      · refine spec_of_baseOK (base_ok n ?_)
        have : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact step (by omega) (fun j hj1 hj2 => ihN j (by omega) hj1)

theorem trans_spec (n : Nat) (h : 10 ≤ n) : TransSpec n := trans_spec_upto n n (Nat.le_refl n) h

theorem cT_nine (n : Nat) (hn : 10 ≤ n) :
    ((run n).2.1.filter (fun p => p.1 ≤ 7 || p.2 == p.1)).length = 9 := by
  show ((run n).2.1.filter transB).length = 9
  have h := trans_spec n hn
  have hmem : ∀ p, p ∈ (run n).2.1.filter transB ↔ p ∈ Tlist n := by
    intro p; rw [List.mem_filter]; exact h p
  have hnd1 : ((run n).2.1.filter transB).Nodup :=
    List.Nodup.sublist List.filter_sublist (gen_nodup n)
  have hnd2 : (Tlist n).Nodup := by
    simp [Tlist, Prod.mk.injEq]
    omega
  have h1 := hnd1.length_le_of_subset (fun x hx => (hmem x).mp hx)
  have h2 := hnd2.length_le_of_subset (fun x hx => (hmem x).mpr hx)
  have hlen : (Tlist n).length = 9 := by simp [Tlist]
  omega



end A252864.Bfs

end

section
-- module SeqBase
/-
  A252864 — Sequence.lean.  ŁAŃCUCH DOWODU KONJEKTURY STOLLA.
  ✅ SKOMPILOWANE: Lean 4.34.0-rc2, BEZ Mathlib.

  Ten plik NIE jest dowodem.  Jest MAPĄ LUK: każde `sorry` to ogniwo, którego
  proza w `DOWOD_A252864_KOMPLET.md` twierdzi, że ma, a którego nie umiem tu podać.
  Lista `sorry` z komentarzami jest głównym produktem tego pliku.

  Kluczowa różnica wobec prozy: tutaj `a n` NIE jest listą liczb ani opisem
  słownym — jest funkcją obliczalną, zdefiniowaną z reguły drzewa (`Tree.run`).
  Dzięki temu teza `stoll` jest zdaniem o KONKRETNYM obiekcie, a nie o intencji.
-/

namespace A252864.Seq

open A252864.Tree

/-- `a n` = liczność n-tego pokolenia, wprost z definicji drzewa Kimberlinga. -/
def a (n : Nat) : Nat := (run n).2.1.length

/-- ① węzeł pojawia się w pokoleniu `n`. -/
def InGen (p : Node) (n : Nat) : Prop := p ∈ (run n).2.1

/-- ② istnieje słowo długości `n` nad {A,B} prowadzące z (0,0) do `p`. -/
def ReachableBy : Node → Nat → Prop
  | p, 0 => p = (0, 0)
  | p, n + 1 => ∃ q, ReachableBy q n ∧ (p = childA q ∨ p = childB q)

/-- Najmniejsza liczba kroków. -/
def IsShortest (p : Node) (n : Nat) : Prop :=
  ReachableBy p n ∧ ∀ m, m < n → ¬ ReachableBy p m

/-! ### 🟢 DOWÓD [R6] — przeniesiony z `T1dev.lean` (24.08.2026)

Definicje `ReachableBy`, `IsShortest`, `InGen` w `T1dev.lean` są ZNAK W ZNAK identyczne
z powyższymi (sprawdzone linia po linii: T1dev:5-10,185 vs Sequence:38-47), a `Node`,
`childA`, `childB`, `run`, `stepAll` pochodzą w obu miejscach z tego samego `Tree.lean`.
Nie dało się użyć `T1.gen_eq_dist` jako termu — to inne STAŁE — więc przeniesione jest
CIAŁO dowodu.  Nic w tezie nie zostało zmienione ani osłabione. -/

/-- kopia lokalnego `push` ze `stepAll`, na poziomie top-level -/
def push (st : Std.HashSet Node × List Node) (c : Node) : Std.HashSet Node × List Node :=
  if st.1.contains c then st else (st.1.insert c, c :: st.2)

def G (st : Std.HashSet Node × List Node) (p : Node) : Std.HashSet Node × List Node :=
  push (push st (childA p)) (childB p)

theorem stepAll_eq (seen : Std.HashSet Node) (cur : List Node) :
    stepAll seen cur = cur.foldl G (seen, []) := rfl

theorem push_contains (st : Std.HashSet Node × List Node) (c x : Node) :
    (push st c).1.contains x = true ↔ (st.1.contains x = true ∨ x = c) := by
  unfold push
  by_cases h : st.1.contains c = true
  · simp only [h, if_true]
    constructor
    · exact Or.inl
    · rintro (hx | rfl); exact hx; exact h
  · simp only [Bool.not_eq_true] at h
    simp [h, Std.HashSet.contains_insert, eq_comm (a := x) (b := c), or_comm]

theorem push_mem (st : Std.HashSet Node × List Node) (c x : Node) :
    x ∈ (push st c).2 ↔ (x ∈ st.2 ∨ (¬ (st.1.contains c = true) ∧ x = c)) := by
  unfold push
  by_cases h : st.1.contains c = true
  · simp [h]
  · simp only [Bool.not_eq_true] at h
    simp [h, or_comm]

theorem push_not_contains (st : Std.HashSet Node × List Node) (c x : Node) :
    ¬ ((push st c).1.contains x = true) ↔ (¬ (st.1.contains x = true) ∧ x ≠ c) := by
  rw [push_contains, not_or]

theorem G_contains (st : Std.HashSet Node × List Node) (p x : Node) :
    (G st p).1.contains x = true ↔ (st.1.contains x = true ∨ x = childA p ∨ x = childB p) := by
  unfold G; rw [push_contains, push_contains, or_assoc]

theorem G_mem (st : Std.HashSet Node × List Node) (p x : Node) :
    x ∈ (G st p).2 ↔ (x ∈ st.2 ∨ (¬ (st.1.contains x = true) ∧ (x = childA p ∨ x = childB p))) := by
  unfold G
  rw [push_mem, push_mem, push_not_contains]
  constructor
  · rintro ((hx | ⟨h1, h2⟩) | ⟨⟨h1, _⟩, h2⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨h2 ▸ h1, Or.inl h2⟩
    · exact Or.inr ⟨h2 ▸ h1, Or.inr h2⟩
  · rintro (hx | ⟨h1, (h2 | h2)⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inl (Or.inr ⟨h2 ▸ h1, h2⟩)
    · by_cases hEq : childB p = childA p
      · exact Or.inl (Or.inr ⟨hEq ▸ h2 ▸ h1, h2.trans hEq⟩)
      · exact Or.inr ⟨⟨h2 ▸ h1, hEq⟩, h2⟩

def Gen1 (l : List Node) (x : Node) : Prop := ∃ q, q ∈ l ∧ (x = childA q ∨ x = childB q)

theorem Gen1_cons (p : Node) (l : List Node) (x : Node) :
    Gen1 (p :: l) x ↔ ((x = childA p ∨ x = childB p) ∨ Gen1 l x) := by
  simp only [Gen1, List.mem_cons]
  constructor
  · rintro ⟨q, (rfl | hq), hc⟩
    · exact Or.inl hc
    · exact Or.inr ⟨q, hq, hc⟩
  · rintro (hc | ⟨q, hq, hc⟩)
    · exact ⟨p, Or.inl rfl, hc⟩
    · exact ⟨q, Or.inr hq, hc⟩

theorem foldG : ∀ (l : List Node) (s₀ : Std.HashSet Node) (acc₀ : List Node),
    (∀ x, (l.foldl G (s₀, acc₀)).1.contains x = true ↔ (s₀.contains x = true ∨ Gen1 l x))
    ∧ (∀ x, x ∈ (l.foldl G (s₀, acc₀)).2
            ↔ (x ∈ acc₀ ∨ (¬ (s₀.contains x = true) ∧ Gen1 l x))) := by
  intro l
  induction l with
  | nil => intro s₀ acc₀; simp [Gen1]
  | cons p l ih =>
      intro s₀ acc₀
      have hst : ((G (s₀, acc₀) p).1, (G (s₀, acc₀) p).2) = G (s₀, acc₀) p := rfl
      have h := ih (G (s₀, acc₀) p).1 (G (s₀, acc₀) p).2
      rw [hst] at h
      rw [List.foldl_cons]
      refine ⟨fun x => ?_, fun x => ?_⟩
      · rw [h.1 x, G_contains, Gen1_cons]
        dsimp only
        rw [or_assoc]
      · rw [h.2 x, G_mem, G_contains, Gen1_cons]
        dsimp only
        constructor
        · rintro ((hx | ⟨h1, h2⟩) | ⟨h1, h2⟩)
          · exact Or.inl hx
          · exact Or.inr ⟨h1, Or.inl h2⟩
          · exact Or.inr ⟨fun hs => h1 (Or.inl hs), Or.inr h2⟩
        · rintro (hx | ⟨h1, (h2 | h2)⟩)
          · exact Or.inl (Or.inl hx)
          · exact Or.inl (Or.inr ⟨h1, h2⟩)
          · by_cases hc : x = childA p ∨ x = childB p
            · exact Or.inl (Or.inr ⟨h1, hc⟩)
            · exact Or.inr ⟨fun hh => hh.elim h1 hc, h2⟩

theorem run_succ_1 (n : Nat) : (run (n+1)).1 = (stepAll (run n).1 (run n).2.1).1 := rfl
theorem run_succ_2 (n : Nat) : (run (n+1)).2.1 = (stepAll (run n).1 (run n).2.1).2 := rfl

theorem exists_le_zero (x : Node) : (∃ m, m ≤ 0 ∧ ReachableBy x m) ↔ ReachableBy x 0 := by
  constructor
  · rintro ⟨m, hm, hr⟩; rw [Nat.le_zero.mp hm] at hr; exact hr
  · intro h; exact ⟨0, Nat.le_refl 0, h⟩

theorem notex_iff (x : Node) (n : Nat) :
    (¬ ∃ m, m ≤ n ∧ ReachableBy x m) ↔ (∀ m, m < n+1 → ¬ ReachableBy x m) := by
  constructor
  · intro h m hm hr; exact h ⟨m, Nat.lt_succ_iff.mp hm, hr⟩
  · rintro h ⟨m, hm, hr⟩; exact h m (Nat.lt_succ_of_le hm) hr

theorem step_key (x : Node) (n : Nat) (hnot : ¬ ∃ m, m ≤ n ∧ ReachableBy x m) :
    ReachableBy x (n+1) ↔ ∃ q, IsShortest q n ∧ (x = childA q ∨ x = childB q) := by
  constructor
  · rintro ⟨q, hq, hc⟩
    refine ⟨q, ⟨hq, ?_⟩, hc⟩
    intro m hm hr
    exact hnot ⟨m+1, Nat.succ_le_of_lt hm, ⟨q, hr, hc⟩⟩
  · rintro ⟨q, ⟨hq, _⟩, hc⟩
    exact ⟨q, hq, hc⟩

/-- Serce [R6]: zbiór `seen` po `n` pokoleniach = węzły osiągalne w ≤ `n` krokach,
    a lista bieżącego pokolenia = węzły o odległości DOKŁADNIE `n`. -/
theorem run_spec : ∀ n : Nat,
    (∀ x, (run n).1.contains x = true ↔ ∃ m, m ≤ n ∧ ReachableBy x m)
    ∧ (∀ x, x ∈ (run n).2.1 ↔ IsShortest x n) := by
  intro n
  induction n with
  | zero =>
      refine ⟨fun x => ?_, fun x => ?_⟩
      · rw [exists_le_zero]
        show ((∅ : Std.HashSet Node).insert (0,0)).contains x = true ↔ x = (0,0)
        rw [Std.HashSet.contains_insert]
        simp [eq_comm (a := x) (b := ((0,0) : Node))]
      · show x ∈ [((0,0) : Node)] ↔ IsShortest x 0
        constructor
        · intro hx
          simp only [List.mem_singleton] at hx
          exact ⟨hx, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
        · intro hx
          simp only [List.mem_singleton]
          exact hx.1
  | succ n ih =>
      have hgen : ∀ x, Gen1 (run n).2.1 x ↔ ∃ q, IsShortest q n ∧ (x = childA q ∨ x = childB q) := by
        intro x
        constructor
        · rintro ⟨q, hq, hc⟩; exact ⟨q, (ih.2 q).mp hq, hc⟩
        · rintro ⟨q, hq, hc⟩; exact ⟨q, (ih.2 q).mpr hq, hc⟩
      have hf := foldG (run n).2.1 (run n).1 []
      refine ⟨fun x => ?_, fun x => ?_⟩
      · rw [run_succ_1, stepAll_eq, hf.1 x, ih.1 x, hgen x]
        constructor
        · rintro (⟨m, hm, hr⟩ | ⟨q, hq, hc⟩)
          · exact ⟨m, Nat.le_succ_of_le hm, hr⟩
          · exact ⟨n+1, Nat.le_refl _, ⟨q, hq.1, hc⟩⟩
        · rintro ⟨m, hm, hr⟩
          by_cases hle : m ≤ n
          · exact Or.inl ⟨m, hle, hr⟩
          · by_cases hex : ∃ m', m' ≤ n ∧ ReachableBy x m'
            · exact Or.inl hex
            · have hm1 : m = n + 1 := by omega
              rw [hm1] at hr
              exact Or.inr ((step_key x n hex).mp hr)
      · rw [run_succ_2, stepAll_eq, hf.2 x, ih.1 x, hgen x]
        simp only [List.not_mem_nil, false_or]
        constructor
        · rintro ⟨hnot, hq⟩
          exact ⟨(step_key x n hnot).mpr hq, (notex_iff x n).mp hnot⟩
        · rintro ⟨hr, hlt⟩
          have hnot : ¬ ∃ m, m ≤ n ∧ ReachableBy x m := (notex_iff x n).mpr hlt
          exact ⟨hnot, (step_key x n hnot).mp hr⟩

theorem gen_eq_dist (p : Node) (n : Nat) : InGen p n ↔ IsShortest p n := (run_spec n).2 p
-- 🟢 ZAMKNIĘTE 24.08.2026 (było: sorry #1 = [R6]).  W komentarzu OEIS ukryte pod słowem „i.e.".
-- CZEGO BRAKUJE: dowodu, że reguła „bierz tylko przy PIERWSZYM wystąpieniu"
-- daje dokładnie odległość w grafie.  Kierunek ⟸ wymaga indukcji po n i tego,
-- że każdy węzeł osiągalny w n krokach ma rodzica osiągalnego w n-1.
-- DLACZEGO NIE DOMKNĄŁEM: to jedyne ogniwo, które wymaga rozumowania o CAŁEJ
-- historii przebiegu (zbiór `seen`), a nie o pojedynczym kroku.

/-! ## 2.  The counterexample, proved rather than merely observed

The OEIS entry comments: "Every ordered pair of nonnegative integers occurs
exactly once in T."  The invariant `j ≤ k` below refutes it in two lines. -/

theorem invariant_j_le_k (p : Node) (n : Nat) (h : ReachableBy p n) : p.1 ≤ p.2 := by
  induction n generalizing p with
  | zero => subst h; exact Nat.le_refl 0
  | succ n ih =>
    obtain ⟨q, hq, hc⟩ := h
    have := ih q hq
    rcases hc with rfl | rfl
    · exact Nat.le_succ_of_le this
    · exact Nat.le_add_left _ _



end A252864.Seq

end

section
-- module ALematDef
/-
  A252864 — ALematDef.lean.   DEFINICJE I OGNIWA ①/② A-LEMATU.
  , rozdzielone 24.08.2026 (F1b).  Lean 4.34.0-rc2, BEZ Mathlib.

  🔴 DLACZEGO TEN PLIK ISTNIEJE (24.08.2026):
  `core_le_dual` (koniec `ALemat.lean`) potrzebuje CAŁEJ maszynerii z `ALematRep`,
  `ALematW4`, `ALematProgi`, `ALematBazy`, `ALematCore`, `ALematGlowna` — a te
  importowały `ALemat`.  Cykl importów.  Rozcięcie: wszystko, czego one potrzebują
  (`L`, `fphi`, `ineq_iff_beatty*`, `no_sqrt5`, `L_step_*`), stoi TUTAJ; `ALemat.lean`
  zostaje z samym A-lematem i importuje `ALematGlowna`.
  ⚠️ ŻADNA TEZA NIE ZOSTAŁA ZMIENIONA — to jest przeniesienie 1:1 linii 24–252
  pliku `ALemat.lean` z 22.08 (kopia sprzed cięcia: `git show HEAD:...ALemat.lean`).

  TEZA (ze zlecenia):  dla `a ≥ 8`, `b ≥ 1`
      l(a, b+1) = l(a, b) + 1   ↔   (a+2b+3)² > 5(a+1)²
-/

namespace A252864.ALemat


/-! ## 1.  `l` jako funkcja OBLICZALNA

`Sequence.lean` ma `IsShortest` jako `Prop` — na tym nie da się liczyć.
Tutaj `L j k` jest funkcją, wyprowadzoną z rodziców węzła `(j,k)`:

  · A-rodzic `(j, k−1)` istnieje ⟺ `k−1 ≥ j`
  · B-rodzic `(k−j, j)` istnieje ⟺ `k−j ≤ j`, czyli `k ≤ 2j`
    (inaczej łamałby niezmiennik `j ≤ k`, dowiedziony w `Sequence.invariant_j_le_k`)

Miara terminacji to `k`, NIE `j+k`: oba wywołania mają drugi argument `< k`
(`k−1 < k` oraz `j+1 < k`).  Z miarą `j+k` gałąź B się nie domyka.

⚠️ Poza dziedziną (`k < j`) wartość jest ustalona arbitralnie — dziedziną drzewa
jest `j ≤ k`, co jest niezmiennikiem obu reguł. -/

def L : Nat → Nat → Nat
  | 0,   k => k
  | j+1, k =>
      if _h1 : k ≤ j+1 then j+2
      else if _h2 : k ≤ 2*(j+1) then
        1 + min (L (j+1) (k-1)) (L (k-(j+1)) (j+1))
      else 1 + L (j+1) (k-1)
termination_by j k => k
decreasing_by
  · omega
  · omega
  · omega

/-! ### Kontrola dodatnia przyrządu

Zmierzone w Pythonie (BFS, prostokąt `[0,400]²`): ta rekursja zgadza się z
odległością w drzewie na **80 601 węzłach, 0 niezgodności**.
Tutaj zostaje kilka wartości jako świadek, że `L` nie jest funkcją stałą ani
zdegenerowaną — inaczej wszystko poniżej byłoby prawdziwe o niczym. -/

def fphi (n : Nat) : Nat := (n + Nat.sqrt (5*n*n)) / 2

/-- `x² > N ↔ x > ⌊√N⌋` w `Nat`.  Nie potrzeba niekwadratowości `N`. -/
theorem sq_gt_iff (x N : Nat) : x*x > N ↔ x > Nat.sqrt N := by
  constructor
  · intro h
    rcases Nat.lt_or_ge (Nat.sqrt N) x with hlt | hge
    · exact hlt
    · exfalso
      have h2 : x*x ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul hge hge
      have h3 := Nat.sqrt_le N
      omega
  · intro h
    have hs : Nat.sqrt N + 1 ≤ x := h
    have h2 : (Nat.sqrt N + 1) * (Nat.sqrt N + 1) ≤ x * x := Nat.mul_le_mul hs hs
    have h3 := Nat.lt_succ_sqrt N
    simp only [Nat.succ_eq_add_one] at h3
    omega

/-- **OGNIWO ① (UDOWODNIONE):** prawa strona A-lematu jest DOKŁADNIE warunkiem
    Beatty'ego na dolnym ciągu Wythoffa.  Zmierzone niezależnie w Pythonie:
    0 niezgodności na 360 000 par `(a,b)` z `a,b ≤ 599`. -/
theorem ineq_iff_beatty (a b : Nat) :
    (a + 2*b + 3)^2 > 5*(a+1)^2 ↔ fphi (a+1) ≤ a + b + 1 := by
  have key : (a + 2*b + 3) * (a + 2*b + 3) > 5*(a+1)*(a+1)
      ↔ (a + 2*b + 3) > Nat.sqrt (5*(a+1)*(a+1)) := sq_gt_iff _ _
  have hpow1 : (a + 2*b + 3)^2 = (a + 2*b + 3) * (a + 2*b + 3) := Nat.pow_two _
  have hpow2 : 5*(a+1)^2 = 5*(a+1)*(a+1) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  unfold fphi
  rw [hpow1, hpow2, key]
  omega

/-! ### OGNIWO ①b — TRZECIA postać prawej strony, najprostsza z nich

Zmierzone (`a < 900`, `0 ≤ b ≤ a`, 405 450 par, 0 niezgodności) i **udowodnione niżej**:
prawa strona A-lematu jest równoważna `⌊(b+1)φ⌋ > a`, czyli zdaniu o DRUGIM węźle `(b+1, a)`.

Powód jest TOŻSAMOŚCIĄ, nie twierdzeniem o ciągach Beatty'ego:
```
   (a+2b+3)² + (2a+1−b)²  =  5(a+1)² + 5(b+1)²
```
⇒ `(a+2b+3)² > 5(a+1)²  ⟺  (2a+1−b)² < 5(b+1)²`, jedno przez drugie.
🔴 **Dlatego `Mathlib.NumberTheory.Rayleigh` NIE jest potrzebny nawet tutaj** — a przez pół
godziny sądziłem, że jest, bo mój pierwszy rachunek miał DWA błędy o jeden (patrz dziennik §9).
Potrzebna jest tylko niewymierność `√5`, i to w postaci czysto arytmetycznej. -/

theorem no_sqrt5 : ∀ c d : Nat, c*c = 5*(d*d) → d = 0 := by
  intro c
  induction c using Nat.strongRecOn with
  | _ c ih =>
    intro d h
    rcases Nat.eq_zero_or_pos d with hd | hd
    · exact hd
    · exfalso
      have hm : (c*c) % 5 = 0 := by omega
      have hmm : (c % 5) * (c % 5) % 5 = 0 := by rw [← Nat.mul_mod]; exact hm
      have hlt : c % 5 < 5 := Nat.mod_lt _ (by omega)
      have h5 : c % 5 = 0 := by
        rcases (show c % 5 = 0 ∨ c % 5 = 1 ∨ c % 5 = 2 ∨ c % 5 = 3 ∨ c % 5 = 4 by omega)
          with h0 | h0 | h0 | h0 | h0 <;> rw [h0] at hmm <;> simp_all
      obtain ⟨e, he⟩ : ∃ e, c = 5*e := ⟨c / 5, by omega⟩
      subst he
      have hprod : 5*e*(5*e) = 25*(e*e) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      have hde : d*d = 5*(e*e) := by omega
      have hdd : d < 5*e := by
        have hpos : 0 < d*d := Nat.mul_pos hd hd
        rcases Nat.lt_or_ge d (5*e) with hh | hh
        · exact hh
        · exfalso
          have hle : (5*e)*(5*e) ≤ d*d := Nat.mul_le_mul hh hh
          omega
      have := ih d hdd e hde
      omega

theorem ineq_iff_beatty_dual (a b : Nat) (hba : b ≤ a) :
    (a + 2*b + 3)^2 > 5*(a+1)^2 ↔ fphi (b+1) > a := by
  obtain ⟨t, rfl⟩ : ∃ t, a = b + t := ⟨a - b, by omega⟩
  have hid : (3*b+t+3)*(3*b+t+3) + (b+2*t+1)*(b+2*t+1)
      = 5*((b+t+1)*(b+t+1)) + 5*((b+1)*(b+1)) := by grind
  have hp1 : (b+t + 2*b + 3)^2 = (3*b+t+3)*(3*b+t+3) := by
    have : b+t+2*b+3 = 3*b+t+3 := by omega
    rw [this, Nat.pow_two]
  have hp2 : 5*(b+t+1)^2 = 5*((b+t+1)*(b+t+1)) := by rw [Nat.pow_two]
  -- prawa strona przez sqrt
  have hs : Nat.sqrt (5*(b+1)*(b+1)) * Nat.sqrt (5*(b+1)*(b+1)) ≤ 5*(b+1)*(b+1) :=
    Nat.sqrt_le _
  have hne : (b+2*t+1)*(b+2*t+1) ≠ 5*((b+1)*(b+1)) := by
    intro hEq
    have := no_sqrt5 _ _ hEq
    omega
  have hkey : (b+2*t+1) ≤ Nat.sqrt (5*(b+1)*(b+1))
      ↔ (b+2*t+1)*(b+2*t+1) ≤ 5*(b+1)*(b+1) := by
    constructor
    · intro h
      have := Nat.mul_le_mul h h
      omega
    · intro h
      rcases Nat.lt_or_ge (Nat.sqrt (5*(b+1)*(b+1))) (b+2*t+1) with hh | hh
      · exfalso
        have h3 := Nat.lt_succ_sqrt (5*(b+1)*(b+1))
        simp only [Nat.succ_eq_add_one] at h3
        have h4 : (Nat.sqrt (5*(b+1)*(b+1)) + 1) * (Nat.sqrt (5*(b+1)*(b+1)) + 1)
            ≤ (b+2*t+1)*(b+2*t+1) := Nat.mul_le_mul hh hh
        omega
      · exact hh
  have hassoc : 5*(b+1)*(b+1) = 5*((b+1)*(b+1)) := by rw [Nat.mul_assoc]
  unfold fphi
  rw [hp1, hp2]
  constructor
  · intro h
    have h2 : (b+2*t+1)*(b+2*t+1) ≤ 5*(b+1)*(b+1) := by omega
    have := hkey.mpr h2
    omega
  · intro h
    have h1 : (b+2*t+1) ≤ Nat.sqrt (5*(b+1)*(b+1)) := by omega
    have h2 := hkey.mp h1
    omega

/-- Prawa strona w trzeciej postaci ⟺ w drugiej.  Wniosek z dwóch powyższych. -/
theorem beatty_forms_agree (a b : Nat) (hba : b ≤ a) :
    fphi (b+1) > a ↔ fphi (a+1) ≤ a + b + 1 := by
  rw [← ineq_iff_beatty_dual a b hba, ineq_iff_beatty]

/-! ## 4.  Rozwinięcia `L` — obie gałęzie, wprost z definicji -/

/-- Gałąź BEZ B-rodzica (`k > 2j`): krok A ZAWSZE zwiększa `L` o 1. -/
theorem L_step_no_B (j k : Nat) (h : 2*(j+1) < k) :
    L (j+1) k = 1 + L (j+1) (k-1) := by
  rw [L]
  have h1 : ¬ (k ≤ j+1) := by omega
  have h2 : ¬ (k ≤ 2*(j+1)) := by omega
  simp [h1, h2]

/-- Gałąź z DWOMA rodzicami (`j < k ≤ 2j`). -/
theorem L_step_two (j k : Nat) (h1 : j+1 < k) (h2 : k ≤ 2*(j+1)) :
    L (j+1) k = 1 + min (L (j+1) (k-1)) (L (k-(j+1)) (j+1)) := by
  rw [L]
  have hn : ¬ (k ≤ j+1) := by omega
  simp [hn, h2]

/-! ## 5.  OGNIWO ② — UDOWODNIONE W CAŁOŚCI: przypadek `b ≥ a`

To jest 37 056 z 76 636 przypadków regionu `R` w prostokącie `[0,400]²` = **48,4%**. -/

/-- Przy `b ≥ a` nierówność zachodzi, bo `a+2b+3 ≥ 3(a+1)` i `9 > 5`. -/
theorem ineq_of_b_ge_a (a b : Nat) (hab : a ≤ b) : (a + 2*b + 3)^2 > 5*(a+1)^2 := by
  have h1 : 3*(a+1) ≤ a + 2*b + 3 := by omega
  have h2 : (3*(a+1)) * (3*(a+1)) ≤ (a + 2*b + 3) * (a + 2*b + 3) := Nat.mul_le_mul h1 h1
  have e : (3*(a+1)) * (3*(a+1)) = 9 * ((a+1) * (a+1)) := by
    simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hpos : 0 < (a+1) * (a+1) := Nat.mul_pos (by omega) (by omega)
  have hpow1 : (a + 2*b + 3)^2 = (a + 2*b + 3) * (a + 2*b + 3) := Nat.pow_two _
  have hpow2 : 5*(a+1)^2 = 5 * ((a+1)*(a+1)) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  omega

/-- **OGNIWO ② (UDOWODNIONE):** przy `b ≥ a` B-rodzic węzła `(a, a+b+1)` NIE ISTNIEJE
    (bo `a+b+1 > 2a`), więc krok A musi zwiększyć `L` o 1 — i nierówność też zachodzi.
    Obie strony równoważności są PRAWDZIWE, więc równoważność zachodzi. -/
theorem A_lemat_case_b_ge_a (a b : Nat) (ha : 8 ≤ a) (hab : a ≤ b) :
    (L a (a+b+1) = L a (a+b) + 1 ↔ (a + 2*b + 3)^2 > 5*(a+1)^2) := by
  cases a with
  | zero => omega
  | succ j =>
    have hk : 2*(j+1) < (j+1)+b+1 := by omega
    have hstep := L_step_no_B j ((j+1)+b+1) hk
    have he : (j+1)+b+1-1 = (j+1)+b := by omega
    rw [he] at hstep
    constructor
    · intro _; exact ineq_of_b_ge_a (j+1) b hab
    · intro _; omega

end A252864.ALemat

end

section
-- module ALematRep
/-
  A252864 — ALematRep.lean.  WARSTWA REPREZENTACJI CYFROWYCH.

  Cel: przełożyć na Lean fundament, na którym stoją OBIE połowy A-lematu:
    · `LEM_A_wstecz.md [W1.1]`  — `ℓ(z) = min { m + Σᵢdᵢ : Σ dᵢφⁱ = z }`
    · `LEM_B_dolne.md  [B4]`    — lemat ruchu cyfrowego

  Bez tej warstwy żaden krok prozy ([W4], [W6], [W7], [W11], [B3.1], [B4]) nie ma
  jak zostać zapisany: to są operacje na REPREZENTACJACH, nie na ścieżkach w drzewie.

  Układ współrzędnych (ustalony 22.08, kontrola ujemna w `ALemat.lean` §8):
      proza `(a,b)`  ↔  węzeł Leana `(j,k) = (a, a+b)`,  czyli `ℓ(a,b) = L a (a+b)`.
-/

namespace A252864.ALemat

/-! ## 0.  `ell` — `L` w układzie prozy -/

/-- `ell a b = ℓ(a,b)` z prozy: koszt dojścia do `z = aφ + b`. -/
def ell (a b : Nat) : Nat := L a (a+b)

theorem ell_00 : ell 0 0 = 0 := by rw [ell, L]

theorem ell_0b (b : Nat) : ell 0 b = b := by rw [ell, L]; omega

/-- `ℓ(a,0) = a+1` dla `a ≥ 1` — to jest [W11.1]. -/
theorem ell_a0 (a : Nat) (ha : 1 ≤ a) : ell a 0 = a + 1 := by
  cases a with
  | zero => omega
  | succ j =>
    rw [ell, L]
    simp

/-- Rekurencja DWÓCH RODZICÓW ([W2] / [B1]) — przypadek `b ≤ a`, B-rodzic istnieje. -/
theorem ell_rec_two (a b : Nat) (hb : 1 ≤ b) (hba : b ≤ a) :
    ell a b = 1 + min (ell a (b-1)) (ell b (a-b)) := by
  cases a with
  | zero => omega
  | succ j =>
    have h1 : (j+1) < (j+1)+b := by omega
    have h2 : (j+1)+b ≤ 2*(j+1) := by omega
    have hstep := L_step_two j ((j+1)+b) h1 h2
    have he : (j+1)+b-1 = (j+1)+(b-1) := by omega
    have he2 : (j+1)+b-(j+1) = b := by omega
    rw [he, he2] at hstep
    have he3 : b + (j+1-b) = j+1 := by omega
    rw [ell, ell, ell, he3, hstep]

/-- Rekurencja — przypadek `a < b`, B-rodzica NIE MA ([W2.1]). -/
theorem ell_rec_one (a b : Nat) (hb : 1 ≤ b) (hab : a < b) :
    ell a b = 1 + ell a (b-1) := by
  cases a with
  | zero => rw [ell_0b, ell_0b]; omega
  | succ j =>
    have h : 2*(j+1) < (j+1)+b := by omega
    have hstep := L_step_no_B j ((j+1)+b) h
    have he : (j+1)+b-1 = (j+1)+(b-1) := by omega
    rw [he] at hstep
    rw [ell, ell, hstep]

/-! ### Górne oszacowania z pojedynczych ruchów -/

/-- Ruch `A : z ↦ z+1`. -/
theorem ell_A (a b : Nat) : ell a (b+1) ≤ ell a b + 1 := by
  rcases Nat.lt_or_ge a (b+1) with h | h
  · rw [ell_rec_one a (b+1) (by omega) h]; simp; omega
  · rw [ell_rec_two a (b+1) (by omega) h]
    have := Nat.min_le_left (ell a (b+1-1)) (ell (b+1) (a-(b+1)))
    simp at this ⊢
    omega

/-- Ruch `A` iterowany. -/
theorem ell_A_iter (a b d : Nat) : ell a (b+d) ≤ ell a b + d := by
  induction d with
  | zero => simp
  | succ n ih =>
    have h1 : ell a (b+n+1) ≤ ell a (b+n) + 1 := ell_A a (b+n)
    have he : b + (n+1) = (b+n)+1 := by omega
    rw [he]
    omega

/-- Ruch `B : z ↦ zφ`, czyli `(a,b) ↦ (a+b, a)`. -/
theorem ell_B (a b : Nat) : ell (a+b) a ≤ ell a b + 1 := by
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    simp only [Nat.zero_add]
    rw [ell_0b]
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; rw [ell_00]; omega
    · rw [ell_a0 b hb]; all_goals omega
  · rw [ell_rec_two (a+b) a (by omega) (by omega)]
    have he : a + b - a = b := by omega
    rw [he]
    have := Nat.min_le_right (ell (a+b) (a-1)) (ell a b)
    omega

/-! ## 1.  REPREZENTACJE CYFROWE

`ds = [d₀, d₁, d₂, …]` (od NAJNIŻSZEJ cyfry).  Wartość `Σ dᵢ φⁱ` zapisana jako
para `(a,b)` znacząca `aφ + b`.  Mnożenie przez `φ`:  `φ(aφ+b) = (a+b)φ + a`. -/

def val : List Nat → Nat × Nat
  | []      => (0, 0)
  | d :: ds => ((val ds).1 + (val ds).2, (val ds).1 + d)

def isZeroL : List Nat → Bool
  | []      => true
  | d :: ds => (d == 0) && isZeroL ds

/-- Stopień `m = max {i : dᵢ > 0}`; dla listy zerowej `0` (konwencja `deg(0,0) := 0`,
    wymagana przez niezależną weryfikację). -/
def deg : List Nat → Nat
  | []      => 0
  | _ :: ds => if isZeroL ds then 0 else 1 + deg ds

/-- Koszt z [W1.1]: `m + Σᵢdᵢ`. -/
def cost (ds : List Nat) : Nat := ds.sum + deg ds

theorem isZeroL_val {ds : List Nat} (h : isZeroL ds = true) : val ds = (0,0) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [isZeroL, Bool.and_eq_true, beq_iff_eq] at h
    have hv := ih h.2
    simp only [val, hv, h.1]

theorem isZeroL_sum {ds : List Nat} (h : isZeroL ds = true) : ds.sum = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [isZeroL, Bool.and_eq_true, beq_iff_eq] at h
    simp [List.sum_cons, ih h.2, h.1]

/-! ### 1a.  `ell ≤ cost` — KAŻDA reprezentacja daje ścieżkę -/

theorem ell_le_cost (ds : List Nat) : ell (val ds).1 (val ds).2 ≤ cost ds := by
  induction ds with
  | nil => simp [val, cost, deg, ell_00]
  | cons d ds ih =>
    by_cases hz : isZeroL ds
    · have hv : val ds = (0,0) := isZeroL_val hz
      have hs : ds.sum = 0 := isZeroL_sum hz
      have hd : deg (d :: ds) = 0 := by simp [deg, hz]
      have hc : cost (d :: ds) = d := by simp [cost, hd, List.sum_cons, hs]
      simp only [val, hv, hc]
      simp only [Nat.zero_add, Nat.add_zero]
      rw [ell_0b]
      all_goals omega
    · have hdeg : deg (d :: ds) = 1 + deg ds := by simp [deg, hz]
      have hcost : cost (d :: ds) = d + 1 + cost ds := by
        simp only [cost, hdeg, List.sum_cons]; omega
      -- `val (d::ds) = (A+B, A+d)` gdzie `(A,B) = val ds`
      have step1 : ell ((val ds).1 + (val ds).2) (val ds).1 ≤ ell (val ds).1 (val ds).2 + 1 :=
        ell_B _ _
      have step2 : ell ((val ds).1 + (val ds).2) ((val ds).1 + d)
          ≤ ell ((val ds).1 + (val ds).2) (val ds).1 + d := ell_A_iter _ _ _
      simp only [val]
      omega

/-! ### 1b.  `∃` reprezentacja optymalna — [W1.1] w drugą stronę -/

/-- `bump` = zwiększenie cyfry `d₀` o 1 (ruch `A` na reprezentacji). -/
def bump : List Nat → List Nat
  | []      => [1]
  | d :: ds => (d+1) :: ds

theorem val_bump (ds : List Nat) : val (bump ds) = ((val ds).1, (val ds).2 + 1) := by
  cases ds with
  | nil => simp [bump, val]
  | cons d ds => simp [bump, val]; omega

theorem cost_bump (ds : List Nat) : cost (bump ds) = cost ds + 1 := by
  cases ds with
  | nil => simp [bump, cost, deg, isZeroL]
  | cons d ds => simp [bump, cost, deg]; omega

theorem val_shift (ds : List Nat) : val (0 :: ds) = ((val ds).1 + (val ds).2, (val ds).1) := by
  simp [val]

theorem cost_shift {ds : List Nat} (h : isZeroL ds = false) :
    cost (0 :: ds) = cost ds + 1 := by
  simp [cost, deg, h]; omega

/-- **[W1.1] — kierunek trudny.**  Dla każdego węzła istnieje reprezentacja
    o koszcie DOKŁADNIE `ell`.  (Razem z `ell_le_cost` daje `ℓ = min kosztów`.) -/
theorem exists_rep_aux : ∀ S a b, a + b ≤ S → ∃ ds, val ds = (a,b) ∧ cost ds ≤ ell a b := by
  intro S
  induction S with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb
    exact ⟨[], by simp [val], by simp [cost, deg, ell_00]⟩
  | succ n ih =>
    intro a b h
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      rcases Nat.eq_zero_or_pos a with ha | ha
      · subst ha; exact ⟨[], by simp [val], by simp [cost, deg, ell_00]⟩
      · refine ⟨[0, a], ?_, ?_⟩
        · simp [val]
        · have hnz : isZeroL [a] = false := by simp [isZeroL]; omega
          rw [cost_shift hnz, ell_a0 a ha]
          simp [cost, deg, isZeroL]
    · rcases Nat.lt_or_ge a b with hab | hab
      · obtain ⟨ds, hv, hc⟩ := ih a (b-1) (by omega)
        refine ⟨bump ds, ?_, ?_⟩
        · rw [val_bump, hv]; simp; omega
        · rw [cost_bump, ell_rec_one a b hb hab]; omega
      · rw [ell_rec_two a b hb hab]
        rcases Nat.le_total (ell a (b-1)) (ell b (a-b)) with hmin | hmin
        · obtain ⟨ds, hv, hc⟩ := ih a (b-1) (by omega)
          refine ⟨bump ds, ?_, ?_⟩
          · rw [val_bump, hv]; simp; omega
          · rw [cost_bump]
            have hm : min (ell a (b-1)) (ell b (a-b)) = ell a (b-1) := Nat.min_eq_left hmin
            omega
        · obtain ⟨ds, hv, hc⟩ := ih b (a-b) (by omega)
          have hnz : isZeroL ds = false := by
            cases hzz : isZeroL ds with
            | false => rfl
            | true =>
              exfalso
              have hz0 := isZeroL_val hzz
              rw [hv, Prod.mk.injEq] at hz0
              omega
          refine ⟨0 :: ds, ?_, ?_⟩
          · rw [val_shift, hv]; simp; omega
          · rw [cost_shift hnz]
            have hm : min (ell a (b-1)) (ell b (a-b)) = ell b (a-b) := Nat.min_eq_right hmin
            omega

/-- **[W1.1] — kierunek trudny.**  Dla każdego węzła istnieje reprezentacja
    o koszcie nie większym niż `ell`. -/
theorem exists_rep (a b : Nat) : ∃ ds, val ds = (a,b) ∧ cost ds ≤ ell a b :=
  exists_rep_aux (a+b) a b (Nat.le_refl _)



/-! ## 2.  MONETA `v₂ = φ² = (1,1)` — czyli `[W6.3–4]` i `[B3.1]` w JEDNYM kroku

Proza `[W6]` robi to w trzech ruchach (dwie monety `v₁` → zamiana `v₁`→`v₀` → scalenie
`φ⁰+φ¹=φ²`).  Netto na cyfrach: `+2v₁ −v₁ +v₀ −v₀ −v₁ +v₂ = +v₂`.
Dlatego tu jest JEDEN lemat, nie trzy. -/

def addv2 : List Nat → List Nat
  | []             => [0,0,1]
  | [d0]           => [d0,0,1]
  | d0 :: d1 :: ds => d0 :: d1 :: bump ds

theorem isZeroL_bump (ds : List Nat) : isZeroL (bump ds) = false := by
  cases ds with
  | nil => simp [bump, isZeroL]
  | cons d ds => simp [bump, isZeroL]

theorem deg_bump (ds : List Nat) : deg (bump ds) = deg ds := by
  cases ds with
  | nil => simp [bump, deg, isZeroL]
  | cons d ds => simp [bump, deg]

theorem sum_bump (ds : List Nat) : (bump ds).sum = ds.sum + 1 := by
  cases ds with
  | nil => simp [bump]
  | cons d ds => simp [bump]; omega

theorem val_addv2 (ds : List Nat) : val (addv2 ds) = ((val ds).1 + 1, (val ds).2 + 1) := by
  cases ds with
  | nil => simp [addv2, val]
  | cons d0 ds0 =>
    cases ds0 with
    | nil => simp [addv2, val]; omega
    | cons d1 ds =>
      simp only [addv2, val, val_bump]
      simp
      omega

theorem cost_addv2 (ds : List Nat) (h : 2 ≤ deg ds) : cost (addv2 ds) = cost ds + 1 := by
  cases ds with
  | nil => simp [deg] at h
  | cons d0 ds0 =>
    cases ds0 with
    | nil => simp [deg, isZeroL] at h
    | cons d1 ds =>
      -- z `deg ≥ 2` wynika, że ogon `ds` jest niezerowy
      have h1 : isZeroL (d1 :: ds) = false := by
        cases hz : isZeroL (d1 :: ds) with
        | false => rfl
        | true => exfalso; simp [deg, hz] at h
      have h2 : deg (d0 :: d1 :: ds) = 1 + deg (d1 :: ds) := by simp [deg, h1]
      have h3 : isZeroL ds = false := by
        cases hz : isZeroL ds with
        | false => rfl
        | true =>
          exfalso
          have h4 : deg (d1 :: ds) = 0 := by simp [deg, hz]
          omega
      have h4 : deg (d1 :: ds) = 1 + deg ds := by simp [deg, h3]
      have h5 : isZeroL (d1 :: bump ds) = false := by
        simp [isZeroL, isZeroL_bump]
      have h6 : deg (d0 :: d1 :: bump ds) = 1 + (1 + deg ds) := by
        simp [deg, h5, isZeroL_bump, deg_bump]
      simp only [addv2, cost, List.sum_cons, sum_bump, h6, h2, h4]
      omega

/-! ### Kształt reprezentacji o stopniu ≤ 1 — jądro `[W7]` -/

theorem deg_le_one_shape (ds : List Nat) (hd : deg ds ≤ 1) (hf : 1 ≤ (val ds).1) :
    cost ds = (val ds).1 + (val ds).2 + 1 := by
  cases ds with
  | nil => simp [val] at hf
  | cons d0 ds0 =>
    cases ds0 with
    | nil => simp [val] at hf
    | cons d1 ds =>
      have h1 : isZeroL (d1 :: ds) = false := by
        cases hz : isZeroL (d1 :: ds) with
        | false => rfl
        | true =>
          exfalso
          have hz2 := isZeroL_val hz
          have key : (val (d0 :: d1 :: ds)).1 = (val (d1 :: ds)).1 + (val (d1 :: ds)).2 := rfl
          rw [key, hz2] at hf
          simp at hf
      have h2 : deg (d0 :: d1 :: ds) = 1 + deg (d1 :: ds) := by simp [deg, h1]
      have h3 : isZeroL ds = true := by
        cases hz : isZeroL ds with
        | true => rfl
        | false =>
          exfalso
          have h4 : deg (d1 :: ds) = 1 + deg ds := by simp [deg, hz]
          omega
      have hv : val ds = (0,0) := isZeroL_val h3
      have hs : ds.sum = 0 := isZeroL_sum h3
      have h4 : deg (d1 :: ds) = 0 := by simp [deg, h3]
      simp only [cost, val, hv, List.sum_cons, hs, h2, h4]
      simp
      omega

/-- **`[W7]` + `[W6.3–4]` = jeden krok.**  Dla `x,y ≥ 1` dodanie monety `v₂` podnosi
    koszt dokładnie o 1 — bo istnieje optymalna reprezentacja stopnia `≥ 2`. -/
theorem ell_add_phi2 (x y : Nat) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    ell (x+1) (y+1) ≤ ell x y + 1 := by
  obtain ⟨ds, hv, hc⟩ := exists_rep x y
  by_cases hd : 2 ≤ deg ds
  · have h1 := ell_le_cost (addv2 ds)
    rw [val_addv2, hv] at h1
    rw [cost_addv2 ds hd] at h1
    simp only at h1
    omega
  · -- stopień ≤ 1  ⟹  `ℓ(x,y) = x+y+1`, a reprezentacja `[y−1, x−1, 1]` ma stopień 2
    have hd1 : deg ds ≤ 1 := by omega
    have hf : 1 ≤ (val ds).1 := by rw [hv]; simpa using hx
    have hshape := deg_le_one_shape ds hd1 hf
    rw [hv] at hshape
    simp only at hshape
    -- kandydat o stopniu 2: `[y−1, x−1, 1]`
    have hve : val [y-1, x-1, 1] = (x, y) := by
      simp [val]; omega
    have hde : deg [y-1, x-1, 1] = 2 := by simp [deg, isZeroL]
    have hce : cost [y-1, x-1, 1] = x + y + 1 := by
      simp [cost, hde]; omega
    have h2 := ell_le_cost (addv2 [y-1, x-1, 1])
    rw [val_addv2, hve] at h2
    rw [cost_addv2 _ (by omega)] at h2
    simp only at h2
    omega

end A252864.ALemat

end

section
-- module ALematW4
/-
  A252864 — ALematW4.lean.  MONETA `v₁ = φ = (1,0)`.

  To jest `[W4]` z `LEM_A_wstecz.md` (LIPSCHITZ W KIERUNKU `φ`).

  🔑 I to jest zarazem CAŁE `[B4]` z `LEM_B_dolne.md` — co jest niezauważonym
  uproszczeniem: `[B4.1]` („jeśli jakaś optymalna reprezentacja ma `d₀ ≥ 1`, to
  `ℓ(c+1,d−1) ≤ ℓ(c,d)`") plus `[B4.2]` („przesłanka ⟺ `χ_A(c,d−1)`") razem
  dają dokładnie `ℓ(c+1, d−1) ≤ ℓ(c, d−1) + 1`, czyli `[W4]`.
  Dwaj agenci napisali w sierpniu to samo zdanie w dwóch plikach, każdy innym dowodem.
-/

namespace A252864.ALemat

/-- Dodanie monety `v₁ = φ`: `d₁ += 1`. -/
def addv1 : List Nat → List Nat
  | []       => [0,1]
  | d0 :: ds => d0 :: bump ds

theorem val_addv1 (ds : List Nat) : val (addv1 ds) = ((val ds).1 + 1, (val ds).2) := by
  cases ds with
  | nil => simp [addv1, val]
  | cons d0 ds =>
    simp only [addv1, val, val_bump]
    simp
    omega

/-- `d₀`-współrzędna dodatnia wymusza stopień `≥ 1` — bo `F₀ = 0`
    (`[W1.1]`: `c = Σ dᵢ Fᵢ`, a `v₀ = (0,1)` nie wnosi nic do pierwszej współrzędnej). -/
theorem deg_pos (ds : List Nat) (h : 1 ≤ (val ds).1) : 1 ≤ deg ds := by
  cases ds with
  | nil => simp [val] at h
  | cons d0 ds =>
    have hz : isZeroL ds = false := by
      cases hzz : isZeroL ds with
      | false => rfl
      | true =>
        exfalso
        have hv := isZeroL_val hzz
        have key : (val (d0 :: ds)).1 = (val ds).1 + (val ds).2 := rfl
        rw [key, hv] at h
        simp at h
    simp [deg, hz]

theorem cost_addv1 (ds : List Nat) (h : 1 ≤ deg ds) : cost (addv1 ds) = cost ds + 1 := by
  cases ds with
  | nil => simp [deg] at h
  | cons d0 ds =>
    have hz : isZeroL ds = false := by
      cases hzz : isZeroL ds with
      | false => rfl
      | true => exfalso; simp [deg, hzz] at h
    have h1 : deg (d0 :: ds) = 1 + deg ds := by simp [deg, hz]
    have h2 : deg (d0 :: bump ds) = 1 + deg ds := by
      simp [deg, isZeroL_bump, deg_bump]
    simp only [addv1, cost, List.sum_cons, sum_bump, h1, h2]
    omega

/-- **`[W4]` LIPSCHITZ (= `[B4]`).**  `ℓ(x+1, y) ≤ ℓ(x, y) + 1` dla `x ≥ 1`. -/
theorem ell_add_phi1 (x y : Nat) (hx : 1 ≤ x) : ell (x+1) y ≤ ell x y + 1 := by
  obtain ⟨ds, hv, hc⟩ := exists_rep x y
  have hf : 1 ≤ (val ds).1 := by rw [hv]; simpa using hx
  have hd : 1 ≤ deg ds := deg_pos ds hf
  have h1 := ell_le_cost (addv1 ds)
  rw [val_addv1, hv] at h1
  rw [cost_addv1 ds hd] at h1
  simp only at h1
  omega

/-! ### `[B4]` w postaci, w jakiej używa jej `[B5]` -/

/-- `χ_A(c, d−1)` (czyli `ℓ(c,d) = ℓ(c,d−1)+1`) pociąga `ℓ(c+1, d−1) ≤ ℓ(c,d)`.
    W prozie `[B4.1]`+`[B4.2]`; tutaj jednolinijkowy wniosek z `[W4]`. -/
theorem B4_move (c d : Nat) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hchi : ell c d = ell c (d-1) + 1) : ell (c+1) (d-1) ≤ ell c d := by
  have := ell_add_phi1 c (d-1) hc
  omega

end A252864.ALemat

end

section
-- module ALematProgi
/-
  A252864 — ALematProgi.lean.  SIEDEM LEMATÓW ARYTMETYCZNYCH: progi w Z[φ] → czysty `Nat`.
  Lean 4.34.0-rc2, BEZ Mathlib, BEZ `sorry`, BEZ `decide`, BEZ `native_decide`.

  Jedyna rzecz spoza czystej liniowej arytmetyki, jakiej używam, to `no_sqrt5`
  z `ALemat.lean` (niewymierność √5 w postaci `c*c = 5*(d*d) → d = 0`).
  Wszystko inne to: tożsamość kwadratowa + `omega` po atomach-iloczynach.

  DWIE TOŻSAMOŚCI, NA KTÓRYCH STOI CAŁY PLIK (obie sprawdzone `grind`-em niżej):
    (3b+s+4)² + (b+2s+3)² = 5(b+s+2)² + 5(b+1)²      -- dla `hi_iff_I1`
    (3d+s+4)² + (d+2s+3)² = 5(d+s+2)² + 5(d+1)²      -- dla `not_hi_B_branch`
  To jest ta sama tożsamość `N(z) + N(z′) = ...` w dwóch podstawieniach.
-/

namespace A252864.ALemat

/-!
  CO ZMIERZYŁEM, A CZEGO NIE (uczciwie, `[N=400]` = kwadrat `(a,b) < 400²`):
  · kontrola dodatnia — żadne zdanie nie jest puste: `Hi` prawdziwe 110 634×,
    fałszywe 49 366×; `I1` prawdziwe 49 119×.  Przesłanki lematów 2–7 mają
    49 119 / 49 119 / 48 967 / 49 366 / 49 366 świadków.
  · mutacja — 4 celowo BŁĘDNE warianty (próg `2 ≤ a`, `a-b` zamiast `a-b-1`,
    `c-d` zamiast `c-d-1`, odwrócone `c < d`) kompilator ODRZUCIŁ 4/4.
  · CIASNOŚĆ ZAŁOŻEŃ, mierzona przez PRÓBĘ ICH ZDJĘCIA:
      `not_hi_b1  (3 ≤ a)` — CIASNE, `a = 2` daje `49 ≤ 45`, fałsz.
      `hi_iff_I1  (b < a)` — POTRZEBNE, kontrświadek `(a,b) = (0,0)`.
      `I1_not_hi_pred (1 ≤ c)` — ZBĘDNE (`I1 0 d` jest zawsze fałszywe).
      `not_hi_A   (1 ≤ d)`  — ZBĘDNE (w `Nat` `0-1 = 0`, teza = przesłanka).
      `not_hi_B_branch (d < c)` — ZBĘDNE, bo `not_hi_lt` wyprowadza je z `¬Hi c d`.
    ⚠️ Trzech zbędnych NIE USUNĄŁEM — sygnatury były zamówione sztywno.
       Zapisuję je jako fakt, nie jako propozycję zmiany.
-/

/-! ## 0.  Definicje progów -/

/-- `Hi a b` ⟺ `z′(a,b) ≥ φ−2`, gdzie `z′ = aφ′+b`.  (Odczytane z `LEM_A_wstecz.md [W1.2]`.) -/
def Hi (a b : Nat) : Prop := 5*(a+1)^2 < (a+2*b+3)^2

/-- `I1 c d` ⟺ `z′(c,d) < −1` (klasa `I₁`). -/
def I1 (c d : Nat) : Prop := (c+2*d+2)^2 < 5*c^2

/-! ## 1.  `hi_iff_I1` — czysta TOŻSAMOŚĆ, nie ciągi Beatty'ego -/

/-- Przy `b < a`: próg `Hi` na `(a,b)` to dokładnie klasa `I₁` na sprzężeniu `(b+1, a−b−1)`.
    Dowód: podstawienie `a = b+s+1` zabija odejmowanie w `Nat`, a potem jedna
    tożsamość kwadratowa i `omega` po czterech atomach-iloczynach. -/
theorem hi_iff_I1 (a b : Nat) (h : b < a) : Hi a b ↔ I1 (b+1) (a-b-1) := by
  obtain ⟨s, rfl⟩ : ∃ s, a = b + s + 1 := ⟨a - b - 1, by omega⟩
  have e0 : b + s + 1 - b - 1 = s := by omega
  simp only [Hi, I1, e0]
  have e1 : b + s + 1 + 1 = b + s + 2 := by omega
  have e2 : b + s + 1 + 2*b + 3 = 3*b + s + 4 := by omega
  have e3 : b + 1 + 2*s + 2 = b + 2*s + 3 := by omega
  rw [e1, e2, e3]
  simp only [Nat.pow_two]
  have hid : (3*b+s+4)*(3*b+s+4) + (b+2*s+3)*(b+2*s+3)
      = 5*((b+s+2)*(b+s+2)) + 5*((b+1)*(b+1)) := by grind
  omega

/-! ## 2.  `I1_not_hi` — klasa `I₁` wyklucza próg -/

/-- Z `(c+2d+2)² < 5c²` wynika `(c+2d+3)² ≤ 5(c+1)²`.
    Klucz: `u := c+2d+2` spełnia `u < 3c` (bo `u² < 5c² ≤ 9c²`), więc
    `(u+1)² = u²+2u+1 ≤ 5c²+2u < 5c²+6c ≤ 5(c+1)²`. -/
theorem I1_not_hi (c d : Nat) (h : I1 c d) : ¬ Hi c d := by
  simp only [I1] at h
  simp only [Hi, Nat.not_lt]
  simp only [Nat.pow_two] at h ⊢
  have hu : c + 2*d + 2 < 3*c := by
    rcases Nat.lt_or_ge (c + 2*d + 2) (3*c) with hh | hh
    · exact hh
    · exfalso
      have hmm : (3*c)*(3*c) ≤ (c+2*d+2)*(c+2*d+2) := Nat.mul_le_mul hh hh
      have e : (3*c)*(3*c) = 9*(c*c) := by grind
      omega
  have hexp1 : (c+2*d+3)*(c+2*d+3) = (c+2*d+2)*(c+2*d+2) + 2*(c+2*d+2) + 1 := by grind
  have hexp2 : 5*((c+1)*(c+1)) = 5*(c*c) + 10*c + 5 := by grind
  omega

/-! ## 3.  `I1_not_hi_pred` — to samo, przesunięte o jeden -/

/-- `¬Hi (c−1) d` to dosłownie `(c+2d+2)² ≤ 5c²`, czyli osłabienie `I1 c d`. -/
theorem I1_not_hi_pred (c d : Nat) (hc : 1 ≤ c) (h : I1 c d) : ¬ Hi (c-1) d := by
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have e0 : c' + 1 - 1 = c' := by omega
  simp only [I1] at h
  simp only [Hi, Nat.not_lt, e0]
  have e1 : c' + 1 + 2*d + 2 = c' + 2*d + 3 := by omega
  rw [e1] at h
  simp only [Nat.pow_two] at h ⊢
  omega

/-! ## 4.  `not_hi_A` — krok `A⁻¹` obniża `z′`, więc brak progu się dziedziczy -/

/-- `¬Hi c d` daje `(c+2d+3)² ≤ 5(c+1)²`; a `c+2(d−1)+3 = c+2d+1 ≤ c+2d+3`,
    więc monotoniczność kwadratu załatwia tezę. -/
theorem not_hi_A (c d : Nat) (hd : 1 ≤ d) (h : ¬ Hi c d) : ¬ Hi c (d-1) := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have e0 : d' + 1 - 1 = d' := by omega
  simp only [Hi, Nat.not_lt, e0] at h ⊢
  have e1 : c + 2*(d'+1) + 3 = c + 2*d' + 5 := by omega
  rw [e1] at h
  simp only [Nat.pow_two] at h ⊢
  have hm : (c+2*d'+3)*(c+2*d'+3) ≤ (c+2*d'+5)*(c+2*d'+5) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-! ## 5.  `not_hi_b1` — próg `b = 1` jest ciasny od `a = 3` -/

/-- `(a+5)² ≤ 5(a+1)²` dla `a ≥ 3`.  Po podstawieniu `a = t+3` zostaje
    `t²+16t+64 ≤ 5t²+40t+80`, czyli `0 ≤ 4t²+24t+16` — liniowo w atomie `t*t`.
    ⚠️ Próg `3` jest ciasny: dla `a = 2` wychodzi `49 ≤ 45`, czyli FAŁSZ. -/
theorem not_hi_b1 (a : Nat) (ha : 3 ≤ a) : ¬ Hi a 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, a = t + 3 := ⟨a - 3, by omega⟩
  simp only [Hi, Nat.not_lt]
  have e1 : t + 3 + 2*1 + 3 = t + 8 := by omega
  have e2 : t + 3 + 1 = t + 4 := by omega
  rw [e1, e2]
  simp only [Nat.pow_two]
  have h1 : (t+8)*(t+8) = t*t + 16*t + 64 := by grind
  have h2 : 5*((t+4)*(t+4)) = 5*(t*t) + 40*t + 80 := by grind
  omega

/-! ## 6.  `not_hi_lt` — brak progu wymusza `d < c` -/

/-- Gdyby `d ≥ c`, to `c+2d+3 ≥ 3(c+1)`, więc `9(c+1)² ≤ (c+2d+3)² ≤ 5(c+1)²`,
    a `(c+1)² ≥ 1` — sprzeczność. -/
theorem not_hi_lt (c d : Nat) (h : ¬ Hi c d) : d < c := by
  simp only [Hi, Nat.not_lt] at h
  rcases Nat.lt_or_ge d c with hh | hh
  · exact hh
  · exfalso
    have h1 : 3*(c+1) ≤ c + 2*d + 3 := by omega
    have h2 : (3*(c+1))*(3*(c+1)) ≤ (c+2*d+3)*(c+2*d+3) := Nat.mul_le_mul h1 h1
    have e : (3*(c+1))*(3*(c+1)) = 9*((c+1)*(c+1)) := by grind
    have hpos : 0 < (c+1)*(c+1) := Nat.mul_pos (by omega) (by omega)
    simp only [Nat.pow_two] at h
    omega

/-! ## 7.  `not_hi_B_branch` — gałąź `B`, jedyne miejsce, gdzie potrzebna jest niewymierność √5

Sens: `z = φu`, `u = (d, c−d)`, `z′ = φ′u′`, a `φ′ < 0`, więc `z′ < φ−2`
przechodzi na `u′ > φ⁻¹`, czyli `(u−1)′ > φ−2`, czyli `Hi d (c−d−1)`.

W `Nat` po podstawieniu `c = d+s+1`:
  przesłanka `(3d+s+4)² ≤ 5(d+s+2)²`,  teza `5(d+1)² < (d+2s+3)²`,
a tożsamość `(3d+s+4)² + (d+2s+3)² = 5(d+s+2)² + 5(d+1)²` zamienia jedno w drugie
— ALE tylko przy nierówności OSTREJ.  Przesłanka daje `≤`.
🔴 Równość `(3d+s+4)² = 5(d+s+2)²` jest wykluczona WYŁĄCZNIE przez `no_sqrt5`
(`d+s+2 ≥ 2 ≠ 0`).  Bez niewymierności √5 ten lemat NIE PRZECHODZI.

⚠️ To zdanie było najpierw ASERCJĄ, potem POMIAREM — świadek: ta sama treść
z wyciętym `hne` daje `error: omega could not prove the goal` (kontrprzykład
`omega` ma dokładnie kształt równości).  `no_sqrt5` NIE pojawia się w
`#print axioms`, bo jest TWIERDZENIEM, nie aksjomatem — audyt aksjomatów
nie jest testem na tę zależność i nie wolno go za taki brać. -/
theorem not_hi_B_branch (c d : Nat) (h1 : d < c) (h : ¬ Hi c d) : Hi d (c-d-1) := by
  obtain ⟨s, rfl⟩ : ∃ s, c = d + s + 1 := ⟨c - d - 1, by omega⟩
  have e0 : d + s + 1 - d - 1 = s := by omega
  simp only [Hi, Nat.not_lt, e0] at h ⊢
  have e1 : d + s + 1 + 2*d + 3 = 3*d + s + 4 := by omega
  have e2 : d + s + 1 + 1 = d + s + 2 := by omega
  rw [e1, e2] at h
  simp only [Nat.pow_two] at h ⊢
  have hid : (3*d+s+4)*(3*d+s+4) + (d+2*s+3)*(d+2*s+3)
      = 5*((d+s+2)*(d+s+2)) + 5*((d+1)*(d+1)) := by grind
  have hne : (3*d+s+4)*(3*d+s+4) ≠ 5*((d+s+2)*(d+s+2)) := by
    intro hEq
    have := no_sqrt5 _ _ hEq
    omega
  omega

end A252864.ALemat

end

section
-- module ALematBazy
/-
  A252864 — ALematBazy.lean.  BAZY INDUKCJI dla A-lematu.
  Lean 4.34.0-rc2, BEZ Mathlib, BEZ `sorry`.

  DWIE RZECZY:
    (A) `[W11.3]` — rodzina `ℓ(k,k−1) ≤ k+1` dla `k ≥ 6`, indukcja po `k`
        z krokiem `ell_add_phi2` (moneta `v₂ = φ²`) i bazą `ℓ(6,5) = 7`.
    (B) skończone wartości `ell` z kaskady wyjątków `LEM_A_wstecz.md [W10]`.

  🔑 JAK ZDOBYTE SĄ WARTOŚCI SKOŃCZONE — to jest cała trudność tego pliku.
  `decide` NIE DZIAŁA na `L`: rekursja jest dobrze ufundowana, więc jądro nie
  redukuje jej do wartości ("reduction got stuck at the Decidable instance").
  `native_decide` też NIE JEST tu użyte.  Zamiast tego każda wartość jest
  ROZWINIĘTA W JĄDRZE: `ell_two3` / `ell_one3` (przepisania rekurencji bez
  odejmowania) stosowane po kolei, aż do przypadków brzegowych `ell a 0 = a+1`
  i `ell 0 b = b`.  Domknięcie rekurencyjne wszystkich celów ma 232 węzły
  i wszystkie są tu wypisane (po rundzie 2: 232).  ⇒ **CAŁY PLIK STOI NA JĄDRZE.**
-/

namespace A252864.ALemat

/-! ## 0.  Przepisania rekurencji BEZ ODEJMOWANIA

`ell_rec_two` / `ell_rec_one` mają w tezie `b-1` i `a-b`.  Na literałach
`rw` nie dopasuje `ell 6 (5-1)` do `ell 6 4`.  Poniższe warianty przenoszą
odejmowanie do hipotez równościowych, dowodzonych przez `omega`. -/

/-- Rekurencja dwóch rodziców, wariant literałowy: `b = b'+1`, `a = b + c`. -/
theorem ell_two3 (a b b' c : Nat) (hb : b = b' + 1) (hc : a = b + c) :
    ell a b = 1 + min (ell a b') (ell b c) := by
  have h1 : 1 ≤ b := by omega
  have h2 : b ≤ a := by omega
  have hstep := ell_rec_two a b h1 h2
  have e1 : b - 1 = b' := by omega
  have e2 : a - b = c := by omega
  rw [e1, e2] at hstep
  exact hstep

/-- Rekurencja jednego rodzica, wariant literałowy: `b = b'+1`, `a < b`. -/
theorem ell_one3 (a b b' : Nat) (hb : b = b' + 1) (hab : a < b) :
    ell a b = 1 + ell a b' := by
  have h1 : 1 ≤ b := by omega
  have hstep := ell_rec_one a b h1 hab
  have e1 : b - 1 = b' := by omega
  rw [e1] at hstep
  exact hstep

/-! ## 1.  DRABINA WARTOŚCI — 232 węzłów domknięcia rekurencyjnego

Wygenerowane mechanicznie z rekurencji, ale KAŻDE stoi na jądrze: `ell_two3`
/ `ell_one3` + wartości niższe.  Kontrola niezależna: własne BFS po grafie
`A:(a,b)→(a,b+1)`, `B:(a,b)→(a+b,a)` ze startem `(0,0)` — 0 niezgodności
z tą rekurencją na wszystkich `(a,b)` z `a,b ≤ 60`. -/

private theorem e_6_0 : ell 6 0 = 7 := ell_a0 6 (by omega)
private theorem e_1_0 : ell 1 0 = 2 := ell_a0 1 (by omega)
private theorem e_1_1 : ell 1 1 = 3 := by
  have h := ell_two3 1 1 0 0 (by omega) (by omega)
  rw [e_1_0] at h
  omega
private theorem e_1_2 : ell 1 2 = 4 := by
  have h := ell_one3 1 2 1 (by omega) (by omega)
  rw [e_1_1] at h
  omega
private theorem e_1_3 : ell 1 3 = 5 := by
  have h := ell_one3 1 3 2 (by omega) (by omega)
  rw [e_1_2] at h
  omega
private theorem e_1_4 : ell 1 4 = 6 := by
  have h := ell_one3 1 4 3 (by omega) (by omega)
  rw [e_1_3] at h
  omega
private theorem e_1_5 : ell 1 5 = 7 := by
  have h := ell_one3 1 5 4 (by omega) (by omega)
  rw [e_1_4] at h
  omega
private theorem e_6_1 : ell 6 1 = 8 := by
  have h := ell_two3 6 1 0 5 (by omega) (by omega)
  rw [e_6_0, e_1_5] at h
  omega
private theorem e_2_0 : ell 2 0 = 3 := ell_a0 2 (by omega)
private theorem e_2_1 : ell 2 1 = 4 := by
  have h := ell_two3 2 1 0 1 (by omega) (by omega)
  rw [e_2_0, e_1_1] at h
  omega
private theorem e_2_2 : ell 2 2 = 4 := by
  have h := ell_two3 2 2 1 0 (by omega) (by omega)
  rw [e_2_1, e_2_0] at h
  omega
private theorem e_2_3 : ell 2 3 = 5 := by
  have h := ell_one3 2 3 2 (by omega) (by omega)
  rw [e_2_2] at h
  omega
private theorem e_2_4 : ell 2 4 = 6 := by
  have h := ell_one3 2 4 3 (by omega) (by omega)
  rw [e_2_3] at h
  omega
private theorem e_6_2 : ell 6 2 = 7 := by
  have h := ell_two3 6 2 1 4 (by omega) (by omega)
  rw [e_6_1, e_2_4] at h
  omega
private theorem e_3_0 : ell 3 0 = 4 := ell_a0 3 (by omega)
private theorem e_3_1 : ell 3 1 = 5 := by
  have h := ell_two3 3 1 0 2 (by omega) (by omega)
  rw [e_3_0, e_1_2] at h
  omega
private theorem e_3_2 : ell 3 2 = 5 := by
  have h := ell_two3 3 2 1 1 (by omega) (by omega)
  rw [e_3_1, e_2_1] at h
  omega
private theorem e_3_3 : ell 3 3 = 5 := by
  have h := ell_two3 3 3 2 0 (by omega) (by omega)
  rw [e_3_2, e_3_0] at h
  omega
private theorem e_6_3 : ell 6 3 = 6 := by
  have h := ell_two3 6 3 2 3 (by omega) (by omega)
  rw [e_6_2, e_3_3] at h
  omega
private theorem e_4_0 : ell 4 0 = 5 := ell_a0 4 (by omega)
private theorem e_4_1 : ell 4 1 = 6 := by
  have h := ell_two3 4 1 0 3 (by omega) (by omega)
  rw [e_4_0, e_1_3] at h
  omega
private theorem e_4_2 : ell 4 2 = 5 := by
  have h := ell_two3 4 2 1 2 (by omega) (by omega)
  rw [e_4_1, e_2_2] at h
  omega
private theorem e_6_4 : ell 6 4 = 6 := by
  have h := ell_two3 6 4 3 2 (by omega) (by omega)
  rw [e_6_3, e_4_2] at h
  omega
private theorem e_5_0 : ell 5 0 = 6 := ell_a0 5 (by omega)
private theorem e_5_1 : ell 5 1 = 7 := by
  have h := ell_two3 5 1 0 4 (by omega) (by omega)
  rw [e_5_0, e_1_4] at h
  omega
private theorem e_6_5 : ell 6 5 = 7 := by
  have h := ell_two3 6 5 4 1 (by omega) (by omega)
  rw [e_6_4, e_5_1] at h
  omega
private theorem e_10_0 : ell 10 0 = 11 := ell_a0 10 (by omega)
private theorem e_1_6 : ell 1 6 = 8 := by
  have h := ell_one3 1 6 5 (by omega) (by omega)
  rw [e_1_5] at h
  omega
private theorem e_1_7 : ell 1 7 = 9 := by
  have h := ell_one3 1 7 6 (by omega) (by omega)
  rw [e_1_6] at h
  omega
private theorem e_1_8 : ell 1 8 = 10 := by
  have h := ell_one3 1 8 7 (by omega) (by omega)
  rw [e_1_7] at h
  omega
private theorem e_1_9 : ell 1 9 = 11 := by
  have h := ell_one3 1 9 8 (by omega) (by omega)
  rw [e_1_8] at h
  omega
private theorem e_10_1 : ell 10 1 = 12 := by
  have h := ell_two3 10 1 0 9 (by omega) (by omega)
  rw [e_10_0, e_1_9] at h
  omega
private theorem e_2_5 : ell 2 5 = 7 := by
  have h := ell_one3 2 5 4 (by omega) (by omega)
  rw [e_2_4] at h
  omega
private theorem e_2_6 : ell 2 6 = 8 := by
  have h := ell_one3 2 6 5 (by omega) (by omega)
  rw [e_2_5] at h
  omega
private theorem e_2_7 : ell 2 7 = 9 := by
  have h := ell_one3 2 7 6 (by omega) (by omega)
  rw [e_2_6] at h
  omega
private theorem e_2_8 : ell 2 8 = 10 := by
  have h := ell_one3 2 8 7 (by omega) (by omega)
  rw [e_2_7] at h
  omega
private theorem e_10_2 : ell 10 2 = 11 := by
  have h := ell_two3 10 2 1 8 (by omega) (by omega)
  rw [e_10_1, e_2_8] at h
  omega
private theorem e_3_4 : ell 3 4 = 6 := by
  have h := ell_one3 3 4 3 (by omega) (by omega)
  rw [e_3_3] at h
  omega
private theorem e_3_5 : ell 3 5 = 7 := by
  have h := ell_one3 3 5 4 (by omega) (by omega)
  rw [e_3_4] at h
  omega
private theorem e_3_6 : ell 3 6 = 8 := by
  have h := ell_one3 3 6 5 (by omega) (by omega)
  rw [e_3_5] at h
  omega
private theorem e_3_7 : ell 3 7 = 9 := by
  have h := ell_one3 3 7 6 (by omega) (by omega)
  rw [e_3_6] at h
  omega
private theorem e_10_3 : ell 10 3 = 10 := by
  have h := ell_two3 10 3 2 7 (by omega) (by omega)
  rw [e_10_2, e_3_7] at h
  omega
private theorem e_4_3 : ell 4 3 = 6 := by
  have h := ell_two3 4 3 2 1 (by omega) (by omega)
  rw [e_4_2, e_3_1] at h
  omega
private theorem e_4_4 : ell 4 4 = 6 := by
  have h := ell_two3 4 4 3 0 (by omega) (by omega)
  rw [e_4_3, e_4_0] at h
  omega
private theorem e_4_5 : ell 4 5 = 7 := by
  have h := ell_one3 4 5 4 (by omega) (by omega)
  rw [e_4_4] at h
  omega
private theorem e_4_6 : ell 4 6 = 8 := by
  have h := ell_one3 4 6 5 (by omega) (by omega)
  rw [e_4_5] at h
  omega
private theorem e_10_4 : ell 10 4 = 9 := by
  have h := ell_two3 10 4 3 6 (by omega) (by omega)
  rw [e_10_3, e_4_6] at h
  omega
private theorem e_5_2 : ell 5 2 = 6 := by
  have h := ell_two3 5 2 1 3 (by omega) (by omega)
  rw [e_5_1, e_2_3] at h
  omega
private theorem e_5_3 : ell 5 3 = 6 := by
  have h := ell_two3 5 3 2 2 (by omega) (by omega)
  rw [e_5_2, e_3_2] at h
  omega
private theorem e_5_4 : ell 5 4 = 7 := by
  have h := ell_two3 5 4 3 1 (by omega) (by omega)
  rw [e_5_3, e_4_1] at h
  omega
private theorem e_5_5 : ell 5 5 = 7 := by
  have h := ell_two3 5 5 4 0 (by omega) (by omega)
  rw [e_5_4, e_5_0] at h
  omega
private theorem e_10_5 : ell 10 5 = 8 := by
  have h := ell_two3 10 5 4 5 (by omega) (by omega)
  rw [e_10_4, e_5_5] at h
  omega
private theorem e_10_6 : ell 10 6 = 7 := by
  have h := ell_two3 10 6 5 4 (by omega) (by omega)
  rw [e_10_5, e_6_4] at h
  omega
private theorem e_7_0 : ell 7 0 = 8 := ell_a0 7 (by omega)
private theorem e_7_1 : ell 7 1 = 9 := by
  have h := ell_two3 7 1 0 6 (by omega) (by omega)
  rw [e_7_0, e_1_6] at h
  omega
private theorem e_7_2 : ell 7 2 = 8 := by
  have h := ell_two3 7 2 1 5 (by omega) (by omega)
  rw [e_7_1, e_2_5] at h
  omega
private theorem e_7_3 : ell 7 3 = 7 := by
  have h := ell_two3 7 3 2 4 (by omega) (by omega)
  rw [e_7_2, e_3_4] at h
  omega
private theorem e_10_7 : ell 10 7 = 8 := by
  have h := ell_two3 10 7 6 3 (by omega) (by omega)
  rw [e_10_6, e_7_3] at h
  omega
private theorem e_11_0 : ell 11 0 = 12 := ell_a0 11 (by omega)
private theorem e_1_10 : ell 1 10 = 12 := by
  have h := ell_one3 1 10 9 (by omega) (by omega)
  rw [e_1_9] at h
  omega
private theorem e_11_1 : ell 11 1 = 13 := by
  have h := ell_two3 11 1 0 10 (by omega) (by omega)
  rw [e_11_0, e_1_10] at h
  omega
private theorem e_2_9 : ell 2 9 = 11 := by
  have h := ell_one3 2 9 8 (by omega) (by omega)
  rw [e_2_8] at h
  omega
private theorem e_11_2 : ell 11 2 = 12 := by
  have h := ell_two3 11 2 1 9 (by omega) (by omega)
  rw [e_11_1, e_2_9] at h
  omega
private theorem e_3_8 : ell 3 8 = 10 := by
  have h := ell_one3 3 8 7 (by omega) (by omega)
  rw [e_3_7] at h
  omega
private theorem e_11_3 : ell 11 3 = 11 := by
  have h := ell_two3 11 3 2 8 (by omega) (by omega)
  rw [e_11_2, e_3_8] at h
  omega
private theorem e_4_7 : ell 4 7 = 9 := by
  have h := ell_one3 4 7 6 (by omega) (by omega)
  rw [e_4_6] at h
  omega
private theorem e_11_4 : ell 11 4 = 10 := by
  have h := ell_two3 11 4 3 7 (by omega) (by omega)
  rw [e_11_3, e_4_7] at h
  omega
private theorem e_5_6 : ell 5 6 = 8 := by
  have h := ell_one3 5 6 5 (by omega) (by omega)
  rw [e_5_5] at h
  omega
private theorem e_11_5 : ell 11 5 = 9 := by
  have h := ell_two3 11 5 4 6 (by omega) (by omega)
  rw [e_11_4, e_5_6] at h
  omega
private theorem e_11_6 : ell 11 6 = 8 := by
  have h := ell_two3 11 6 5 5 (by omega) (by omega)
  rw [e_11_5, e_6_5] at h
  omega
private theorem e_7_4 : ell 7 4 = 7 := by
  have h := ell_two3 7 4 3 3 (by omega) (by omega)
  rw [e_7_3, e_4_3] at h
  omega
private theorem e_11_7 : ell 11 7 = 8 := by
  have h := ell_two3 11 7 6 4 (by omega) (by omega)
  rw [e_11_6, e_7_4] at h
  omega
private theorem e_8_0 : ell 8 0 = 9 := ell_a0 8 (by omega)
private theorem e_8_1 : ell 8 1 = 10 := by
  have h := ell_two3 8 1 0 7 (by omega) (by omega)
  rw [e_8_0, e_1_7] at h
  omega
private theorem e_8_2 : ell 8 2 = 9 := by
  have h := ell_two3 8 2 1 6 (by omega) (by omega)
  rw [e_8_1, e_2_6] at h
  omega
private theorem e_8_3 : ell 8 3 = 8 := by
  have h := ell_two3 8 3 2 5 (by omega) (by omega)
  rw [e_8_2, e_3_5] at h
  omega
private theorem e_11_8 : ell 11 8 = 9 := by
  have h := ell_two3 11 8 7 3 (by omega) (by omega)
  rw [e_11_7, e_8_3] at h
  omega
private theorem e_13_0 : ell 13 0 = 14 := ell_a0 13 (by omega)
private theorem e_1_11 : ell 1 11 = 13 := by
  have h := ell_one3 1 11 10 (by omega) (by omega)
  rw [e_1_10] at h
  omega
private theorem e_1_12 : ell 1 12 = 14 := by
  have h := ell_one3 1 12 11 (by omega) (by omega)
  rw [e_1_11] at h
  omega
private theorem e_13_1 : ell 13 1 = 15 := by
  have h := ell_two3 13 1 0 12 (by omega) (by omega)
  rw [e_13_0, e_1_12] at h
  omega
private theorem e_2_10 : ell 2 10 = 12 := by
  have h := ell_one3 2 10 9 (by omega) (by omega)
  rw [e_2_9] at h
  omega
private theorem e_2_11 : ell 2 11 = 13 := by
  have h := ell_one3 2 11 10 (by omega) (by omega)
  rw [e_2_10] at h
  omega
private theorem e_13_2 : ell 13 2 = 14 := by
  have h := ell_two3 13 2 1 11 (by omega) (by omega)
  rw [e_13_1, e_2_11] at h
  omega
private theorem e_3_9 : ell 3 9 = 11 := by
  have h := ell_one3 3 9 8 (by omega) (by omega)
  rw [e_3_8] at h
  omega
private theorem e_3_10 : ell 3 10 = 12 := by
  have h := ell_one3 3 10 9 (by omega) (by omega)
  rw [e_3_9] at h
  omega
private theorem e_13_3 : ell 13 3 = 13 := by
  have h := ell_two3 13 3 2 10 (by omega) (by omega)
  rw [e_13_2, e_3_10] at h
  omega
private theorem e_4_8 : ell 4 8 = 10 := by
  have h := ell_one3 4 8 7 (by omega) (by omega)
  rw [e_4_7] at h
  omega
private theorem e_4_9 : ell 4 9 = 11 := by
  have h := ell_one3 4 9 8 (by omega) (by omega)
  rw [e_4_8] at h
  omega
private theorem e_13_4 : ell 13 4 = 12 := by
  have h := ell_two3 13 4 3 9 (by omega) (by omega)
  rw [e_13_3, e_4_9] at h
  omega
private theorem e_5_7 : ell 5 7 = 9 := by
  have h := ell_one3 5 7 6 (by omega) (by omega)
  rw [e_5_6] at h
  omega
private theorem e_5_8 : ell 5 8 = 10 := by
  have h := ell_one3 5 8 7 (by omega) (by omega)
  rw [e_5_7] at h
  omega
private theorem e_13_5 : ell 13 5 = 11 := by
  have h := ell_two3 13 5 4 8 (by omega) (by omega)
  rw [e_13_4, e_5_8] at h
  omega
private theorem e_6_6 : ell 6 6 = 8 := by
  have h := ell_two3 6 6 5 0 (by omega) (by omega)
  rw [e_6_5, e_6_0] at h
  omega
private theorem e_6_7 : ell 6 7 = 9 := by
  have h := ell_one3 6 7 6 (by omega) (by omega)
  rw [e_6_6] at h
  omega
private theorem e_13_6 : ell 13 6 = 10 := by
  have h := ell_two3 13 6 5 7 (by omega) (by omega)
  rw [e_13_5, e_6_7] at h
  omega
private theorem e_7_5 : ell 7 5 = 7 := by
  have h := ell_two3 7 5 4 2 (by omega) (by omega)
  rw [e_7_4, e_5_2] at h
  omega
private theorem e_7_6 : ell 7 6 = 8 := by
  have h := ell_two3 7 6 5 1 (by omega) (by omega)
  rw [e_7_5, e_6_1] at h
  omega
private theorem e_13_7 : ell 13 7 = 9 := by
  have h := ell_two3 13 7 6 6 (by omega) (by omega)
  rw [e_13_6, e_7_6] at h
  omega
private theorem e_8_4 : ell 8 4 = 7 := by
  have h := ell_two3 8 4 3 4 (by omega) (by omega)
  rw [e_8_3, e_4_4] at h
  omega
private theorem e_8_5 : ell 8 5 = 7 := by
  have h := ell_two3 8 5 4 3 (by omega) (by omega)
  rw [e_8_4, e_5_3] at h
  omega
private theorem e_13_8 : ell 13 8 = 8 := by
  have h := ell_two3 13 8 7 5 (by omega) (by omega)
  rw [e_13_7, e_8_5] at h
  omega
private theorem e_9_0 : ell 9 0 = 10 := ell_a0 9 (by omega)
private theorem e_9_1 : ell 9 1 = 11 := by
  have h := ell_two3 9 1 0 8 (by omega) (by omega)
  rw [e_9_0, e_1_8] at h
  omega
private theorem e_9_2 : ell 9 2 = 10 := by
  have h := ell_two3 9 2 1 7 (by omega) (by omega)
  rw [e_9_1, e_2_7] at h
  omega
private theorem e_9_3 : ell 9 3 = 9 := by
  have h := ell_two3 9 3 2 6 (by omega) (by omega)
  rw [e_9_2, e_3_6] at h
  omega
private theorem e_9_4 : ell 9 4 = 8 := by
  have h := ell_two3 9 4 3 5 (by omega) (by omega)
  rw [e_9_3, e_4_5] at h
  omega
private theorem e_1_13 : ell 1 13 = 15 := by
  have h := ell_one3 1 13 12 (by omega) (by omega)
  rw [e_1_12] at h
  omega
private theorem e_2_12 : ell 2 12 = 14 := by
  have h := ell_one3 2 12 11 (by omega) (by omega)
  rw [e_2_11] at h
  omega
private theorem e_3_11 : ell 3 11 = 13 := by
  have h := ell_one3 3 11 10 (by omega) (by omega)
  rw [e_3_10] at h
  omega
private theorem e_4_10 : ell 4 10 = 12 := by
  have h := ell_one3 4 10 9 (by omega) (by omega)
  rw [e_4_9] at h
  omega
private theorem e_5_9 : ell 5 9 = 11 := by
  have h := ell_one3 5 9 8 (by omega) (by omega)
  rw [e_5_8] at h
  omega
private theorem e_6_8 : ell 6 8 = 10 := by
  have h := ell_one3 6 8 7 (by omega) (by omega)
  rw [e_6_7] at h
  omega
private theorem e_7_7 : ell 7 7 = 9 := by
  have h := ell_two3 7 7 6 0 (by omega) (by omega)
  rw [e_7_6, e_7_0] at h
  omega
private theorem e_8_6 : ell 8 6 = 8 := by
  have h := ell_two3 8 6 5 2 (by omega) (by omega)
  rw [e_8_5, e_6_2] at h
  omega
private theorem e_9_5 : ell 9 5 = 8 := by
  have h := ell_two3 9 5 4 4 (by omega) (by omega)
  rw [e_9_4, e_5_4] at h
  omega
private theorem e_15_0 : ell 15 0 = 16 := ell_a0 15 (by omega)
private theorem e_1_14 : ell 1 14 = 16 := by
  have h := ell_one3 1 14 13 (by omega) (by omega)
  rw [e_1_13] at h
  omega
private theorem e_15_1 : ell 15 1 = 17 := by
  have h := ell_two3 15 1 0 14 (by omega) (by omega)
  rw [e_15_0, e_1_14] at h
  omega
private theorem e_2_13 : ell 2 13 = 15 := by
  have h := ell_one3 2 13 12 (by omega) (by omega)
  rw [e_2_12] at h
  omega
private theorem e_15_2 : ell 15 2 = 16 := by
  have h := ell_two3 15 2 1 13 (by omega) (by omega)
  rw [e_15_1, e_2_13] at h
  omega
private theorem e_3_12 : ell 3 12 = 14 := by
  have h := ell_one3 3 12 11 (by omega) (by omega)
  rw [e_3_11] at h
  omega
private theorem e_15_3 : ell 15 3 = 15 := by
  have h := ell_two3 15 3 2 12 (by omega) (by omega)
  rw [e_15_2, e_3_12] at h
  omega
private theorem e_4_11 : ell 4 11 = 13 := by
  have h := ell_one3 4 11 10 (by omega) (by omega)
  rw [e_4_10] at h
  omega
private theorem e_15_4 : ell 15 4 = 14 := by
  have h := ell_two3 15 4 3 11 (by omega) (by omega)
  rw [e_15_3, e_4_11] at h
  omega
private theorem e_5_10 : ell 5 10 = 12 := by
  have h := ell_one3 5 10 9 (by omega) (by omega)
  rw [e_5_9] at h
  omega
private theorem e_15_5 : ell 15 5 = 13 := by
  have h := ell_two3 15 5 4 10 (by omega) (by omega)
  rw [e_15_4, e_5_10] at h
  omega
private theorem e_6_9 : ell 6 9 = 11 := by
  have h := ell_one3 6 9 8 (by omega) (by omega)
  rw [e_6_8] at h
  omega
private theorem e_15_6 : ell 15 6 = 12 := by
  have h := ell_two3 15 6 5 9 (by omega) (by omega)
  rw [e_15_5, e_6_9] at h
  omega
private theorem e_7_8 : ell 7 8 = 10 := by
  have h := ell_one3 7 8 7 (by omega) (by omega)
  rw [e_7_7] at h
  omega
private theorem e_15_7 : ell 15 7 = 11 := by
  have h := ell_two3 15 7 6 8 (by omega) (by omega)
  rw [e_15_6, e_7_8] at h
  omega
private theorem e_8_7 : ell 8 7 = 9 := by
  have h := ell_two3 8 7 6 1 (by omega) (by omega)
  rw [e_8_6, e_7_1] at h
  omega
private theorem e_15_8 : ell 15 8 = 10 := by
  have h := ell_two3 15 8 7 7 (by omega) (by omega)
  rw [e_15_7, e_8_7] at h
  omega
private theorem e_9_6 : ell 9 6 = 7 := by
  have h := ell_two3 9 6 5 3 (by omega) (by omega)
  rw [e_9_5, e_6_3] at h
  omega
private theorem e_15_9 : ell 15 9 = 8 := by
  have h := ell_two3 15 9 8 6 (by omega) (by omega)
  rw [e_15_8, e_9_6] at h
  omega
private theorem e_16_0 : ell 16 0 = 17 := ell_a0 16 (by omega)
private theorem e_1_15 : ell 1 15 = 17 := by
  have h := ell_one3 1 15 14 (by omega) (by omega)
  rw [e_1_14] at h
  omega
private theorem e_16_1 : ell 16 1 = 18 := by
  have h := ell_two3 16 1 0 15 (by omega) (by omega)
  rw [e_16_0, e_1_15] at h
  omega
private theorem e_2_14 : ell 2 14 = 16 := by
  have h := ell_one3 2 14 13 (by omega) (by omega)
  rw [e_2_13] at h
  omega
private theorem e_16_2 : ell 16 2 = 17 := by
  have h := ell_two3 16 2 1 14 (by omega) (by omega)
  rw [e_16_1, e_2_14] at h
  omega
private theorem e_3_13 : ell 3 13 = 15 := by
  have h := ell_one3 3 13 12 (by omega) (by omega)
  rw [e_3_12] at h
  omega
private theorem e_16_3 : ell 16 3 = 16 := by
  have h := ell_two3 16 3 2 13 (by omega) (by omega)
  rw [e_16_2, e_3_13] at h
  omega
private theorem e_4_12 : ell 4 12 = 14 := by
  have h := ell_one3 4 12 11 (by omega) (by omega)
  rw [e_4_11] at h
  omega
private theorem e_16_4 : ell 16 4 = 15 := by
  have h := ell_two3 16 4 3 12 (by omega) (by omega)
  rw [e_16_3, e_4_12] at h
  omega
private theorem e_5_11 : ell 5 11 = 13 := by
  have h := ell_one3 5 11 10 (by omega) (by omega)
  rw [e_5_10] at h
  omega
private theorem e_16_5 : ell 16 5 = 14 := by
  have h := ell_two3 16 5 4 11 (by omega) (by omega)
  rw [e_16_4, e_5_11] at h
  omega
private theorem e_6_10 : ell 6 10 = 12 := by
  have h := ell_one3 6 10 9 (by omega) (by omega)
  rw [e_6_9] at h
  omega
private theorem e_16_6 : ell 16 6 = 13 := by
  have h := ell_two3 16 6 5 10 (by omega) (by omega)
  rw [e_16_5, e_6_10] at h
  omega
private theorem e_7_9 : ell 7 9 = 11 := by
  have h := ell_one3 7 9 8 (by omega) (by omega)
  rw [e_7_8] at h
  omega
private theorem e_16_7 : ell 16 7 = 12 := by
  have h := ell_two3 16 7 6 9 (by omega) (by omega)
  rw [e_16_6, e_7_9] at h
  omega
private theorem e_8_8 : ell 8 8 = 10 := by
  have h := ell_two3 8 8 7 0 (by omega) (by omega)
  rw [e_8_7, e_8_0] at h
  omega
private theorem e_16_8 : ell 16 8 = 11 := by
  have h := ell_two3 16 8 7 8 (by omega) (by omega)
  rw [e_16_7, e_8_8] at h
  omega
private theorem e_9_7 : ell 9 7 = 8 := by
  have h := ell_two3 9 7 6 2 (by omega) (by omega)
  rw [e_9_6, e_7_2] at h
  omega
private theorem e_16_9 : ell 16 9 = 9 := by
  have h := ell_two3 16 9 8 7 (by omega) (by omega)
  rw [e_16_8, e_9_7] at h
  omega
private theorem e_16_10 : ell 16 10 = 8 := by
  have h := ell_two3 16 10 9 6 (by omega) (by omega)
  rw [e_16_9, e_10_6] at h
  omega
private theorem e_20_0 : ell 20 0 = 21 := ell_a0 20 (by omega)
private theorem e_1_16 : ell 1 16 = 18 := by
  have h := ell_one3 1 16 15 (by omega) (by omega)
  rw [e_1_15] at h
  omega
private theorem e_1_17 : ell 1 17 = 19 := by
  have h := ell_one3 1 17 16 (by omega) (by omega)
  rw [e_1_16] at h
  omega
private theorem e_1_18 : ell 1 18 = 20 := by
  have h := ell_one3 1 18 17 (by omega) (by omega)
  rw [e_1_17] at h
  omega
private theorem e_1_19 : ell 1 19 = 21 := by
  have h := ell_one3 1 19 18 (by omega) (by omega)
  rw [e_1_18] at h
  omega
private theorem e_20_1 : ell 20 1 = 22 := by
  have h := ell_two3 20 1 0 19 (by omega) (by omega)
  rw [e_20_0, e_1_19] at h
  omega
private theorem e_2_15 : ell 2 15 = 17 := by
  have h := ell_one3 2 15 14 (by omega) (by omega)
  rw [e_2_14] at h
  omega
private theorem e_2_16 : ell 2 16 = 18 := by
  have h := ell_one3 2 16 15 (by omega) (by omega)
  rw [e_2_15] at h
  omega
private theorem e_2_17 : ell 2 17 = 19 := by
  have h := ell_one3 2 17 16 (by omega) (by omega)
  rw [e_2_16] at h
  omega
private theorem e_2_18 : ell 2 18 = 20 := by
  have h := ell_one3 2 18 17 (by omega) (by omega)
  rw [e_2_17] at h
  omega
private theorem e_20_2 : ell 20 2 = 21 := by
  have h := ell_two3 20 2 1 18 (by omega) (by omega)
  rw [e_20_1, e_2_18] at h
  omega
private theorem e_3_14 : ell 3 14 = 16 := by
  have h := ell_one3 3 14 13 (by omega) (by omega)
  rw [e_3_13] at h
  omega
private theorem e_3_15 : ell 3 15 = 17 := by
  have h := ell_one3 3 15 14 (by omega) (by omega)
  rw [e_3_14] at h
  omega
private theorem e_3_16 : ell 3 16 = 18 := by
  have h := ell_one3 3 16 15 (by omega) (by omega)
  rw [e_3_15] at h
  omega
private theorem e_3_17 : ell 3 17 = 19 := by
  have h := ell_one3 3 17 16 (by omega) (by omega)
  rw [e_3_16] at h
  omega
private theorem e_20_3 : ell 20 3 = 20 := by
  have h := ell_two3 20 3 2 17 (by omega) (by omega)
  rw [e_20_2, e_3_17] at h
  omega
private theorem e_4_13 : ell 4 13 = 15 := by
  have h := ell_one3 4 13 12 (by omega) (by omega)
  rw [e_4_12] at h
  omega
private theorem e_4_14 : ell 4 14 = 16 := by
  have h := ell_one3 4 14 13 (by omega) (by omega)
  rw [e_4_13] at h
  omega
private theorem e_4_15 : ell 4 15 = 17 := by
  have h := ell_one3 4 15 14 (by omega) (by omega)
  rw [e_4_14] at h
  omega
private theorem e_4_16 : ell 4 16 = 18 := by
  have h := ell_one3 4 16 15 (by omega) (by omega)
  rw [e_4_15] at h
  omega
private theorem e_20_4 : ell 20 4 = 19 := by
  have h := ell_two3 20 4 3 16 (by omega) (by omega)
  rw [e_20_3, e_4_16] at h
  omega
private theorem e_5_12 : ell 5 12 = 14 := by
  have h := ell_one3 5 12 11 (by omega) (by omega)
  rw [e_5_11] at h
  omega
private theorem e_5_13 : ell 5 13 = 15 := by
  have h := ell_one3 5 13 12 (by omega) (by omega)
  rw [e_5_12] at h
  omega
private theorem e_5_14 : ell 5 14 = 16 := by
  have h := ell_one3 5 14 13 (by omega) (by omega)
  rw [e_5_13] at h
  omega
private theorem e_5_15 : ell 5 15 = 17 := by
  have h := ell_one3 5 15 14 (by omega) (by omega)
  rw [e_5_14] at h
  omega
private theorem e_20_5 : ell 20 5 = 18 := by
  have h := ell_two3 20 5 4 15 (by omega) (by omega)
  rw [e_20_4, e_5_15] at h
  omega
private theorem e_6_11 : ell 6 11 = 13 := by
  have h := ell_one3 6 11 10 (by omega) (by omega)
  rw [e_6_10] at h
  omega
private theorem e_6_12 : ell 6 12 = 14 := by
  have h := ell_one3 6 12 11 (by omega) (by omega)
  rw [e_6_11] at h
  omega
private theorem e_6_13 : ell 6 13 = 15 := by
  have h := ell_one3 6 13 12 (by omega) (by omega)
  rw [e_6_12] at h
  omega
private theorem e_6_14 : ell 6 14 = 16 := by
  have h := ell_one3 6 14 13 (by omega) (by omega)
  rw [e_6_13] at h
  omega
private theorem e_20_6 : ell 20 6 = 17 := by
  have h := ell_two3 20 6 5 14 (by omega) (by omega)
  rw [e_20_5, e_6_14] at h
  omega
private theorem e_7_10 : ell 7 10 = 12 := by
  have h := ell_one3 7 10 9 (by omega) (by omega)
  rw [e_7_9] at h
  omega
private theorem e_7_11 : ell 7 11 = 13 := by
  have h := ell_one3 7 11 10 (by omega) (by omega)
  rw [e_7_10] at h
  omega
private theorem e_7_12 : ell 7 12 = 14 := by
  have h := ell_one3 7 12 11 (by omega) (by omega)
  rw [e_7_11] at h
  omega
private theorem e_7_13 : ell 7 13 = 15 := by
  have h := ell_one3 7 13 12 (by omega) (by omega)
  rw [e_7_12] at h
  omega
private theorem e_20_7 : ell 20 7 = 16 := by
  have h := ell_two3 20 7 6 13 (by omega) (by omega)
  rw [e_20_6, e_7_13] at h
  omega
private theorem e_8_9 : ell 8 9 = 11 := by
  have h := ell_one3 8 9 8 (by omega) (by omega)
  rw [e_8_8] at h
  omega
private theorem e_8_10 : ell 8 10 = 12 := by
  have h := ell_one3 8 10 9 (by omega) (by omega)
  rw [e_8_9] at h
  omega
private theorem e_8_11 : ell 8 11 = 13 := by
  have h := ell_one3 8 11 10 (by omega) (by omega)
  rw [e_8_10] at h
  omega
private theorem e_8_12 : ell 8 12 = 14 := by
  have h := ell_one3 8 12 11 (by omega) (by omega)
  rw [e_8_11] at h
  omega
private theorem e_20_8 : ell 20 8 = 15 := by
  have h := ell_two3 20 8 7 12 (by omega) (by omega)
  rw [e_20_7, e_8_12] at h
  omega
private theorem e_9_8 : ell 9 8 = 9 := by
  have h := ell_two3 9 8 7 1 (by omega) (by omega)
  rw [e_9_7, e_8_1] at h
  omega
private theorem e_9_9 : ell 9 9 = 10 := by
  have h := ell_two3 9 9 8 0 (by omega) (by omega)
  rw [e_9_8, e_9_0] at h
  omega
private theorem e_9_10 : ell 9 10 = 11 := by
  have h := ell_one3 9 10 9 (by omega) (by omega)
  rw [e_9_9] at h
  omega
private theorem e_9_11 : ell 9 11 = 12 := by
  have h := ell_one3 9 11 10 (by omega) (by omega)
  rw [e_9_10] at h
  omega
private theorem e_20_9 : ell 20 9 = 13 := by
  have h := ell_two3 20 9 8 11 (by omega) (by omega)
  rw [e_20_8, e_9_11] at h
  omega
private theorem e_10_8 : ell 10 8 = 9 := by
  have h := ell_two3 10 8 7 2 (by omega) (by omega)
  rw [e_10_7, e_8_2] at h
  omega
private theorem e_10_9 : ell 10 9 = 10 := by
  have h := ell_two3 10 9 8 1 (by omega) (by omega)
  rw [e_10_8, e_9_1] at h
  omega
private theorem e_10_10 : ell 10 10 = 11 := by
  have h := ell_two3 10 10 9 0 (by omega) (by omega)
  rw [e_10_9, e_10_0] at h
  omega
private theorem e_20_10 : ell 20 10 = 12 := by
  have h := ell_two3 20 10 9 10 (by omega) (by omega)
  rw [e_20_9, e_10_10] at h
  omega
private theorem e_11_9 : ell 11 9 = 10 := by
  have h := ell_two3 11 9 8 2 (by omega) (by omega)
  rw [e_11_8, e_9_2] at h
  omega
private theorem e_20_11 : ell 20 11 = 11 := by
  have h := ell_two3 20 11 10 9 (by omega) (by omega)
  rw [e_20_10, e_11_9] at h
  omega
private theorem e_12_0 : ell 12 0 = 13 := ell_a0 12 (by omega)
private theorem e_12_1 : ell 12 1 = 14 := by
  have h := ell_two3 12 1 0 11 (by omega) (by omega)
  rw [e_12_0, e_1_11] at h
  omega
private theorem e_12_2 : ell 12 2 = 13 := by
  have h := ell_two3 12 2 1 10 (by omega) (by omega)
  rw [e_12_1, e_2_10] at h
  omega
private theorem e_12_3 : ell 12 3 = 12 := by
  have h := ell_two3 12 3 2 9 (by omega) (by omega)
  rw [e_12_2, e_3_9] at h
  omega
private theorem e_12_4 : ell 12 4 = 11 := by
  have h := ell_two3 12 4 3 8 (by omega) (by omega)
  rw [e_12_3, e_4_8] at h
  omega
private theorem e_12_5 : ell 12 5 = 10 := by
  have h := ell_two3 12 5 4 7 (by omega) (by omega)
  rw [e_12_4, e_5_7] at h
  omega
private theorem e_12_6 : ell 12 6 = 9 := by
  have h := ell_two3 12 6 5 6 (by omega) (by omega)
  rw [e_12_5, e_6_6] at h
  omega
private theorem e_12_7 : ell 12 7 = 8 := by
  have h := ell_two3 12 7 6 5 (by omega) (by omega)
  rw [e_12_6, e_7_5] at h
  omega
private theorem e_12_8 : ell 12 8 = 8 := by
  have h := ell_two3 12 8 7 4 (by omega) (by omega)
  rw [e_12_7, e_8_4] at h
  omega
private theorem e_20_12 : ell 20 12 = 9 := by
  have h := ell_two3 20 12 11 8 (by omega) (by omega)
  rw [e_20_11, e_12_8] at h
  omega

/-! ## 2.  CZĘŚĆ A — `[W11.3]`: rodzina `ℓ(k,k−1) ≤ k+1` dla `k ≥ 6`

Krok to `ell_add_phi2` (dodanie monety `v₂ = φ² = (1,1)`, czyli `[W7]`+`[W6.3–4]`+`[B3.1]`):
`ℓ(k,k−1) = ℓ((k−1)+1, (k−2)+1) ≤ ℓ(k−1,k−2) + 1`.
Baza to `ℓ(6,5) = 7` — zdobyta w §1, jądrowo.

⚠️ Próg `k ≥ 6` jest CIASNY, nie ostrożnościowy: `ℓ(k,k−1) = k+2` dla `k = 2,3,4,5`
(patrz §3, `ell_2_1 … ell_5_4`) — to są prawdziwe wyjątki `[W11.4]`, korzeń kaskady. -/

private theorem ell_diag_aux : ∀ m k j, k = m+6 → j = m+5 → ell k j ≤ m+7 := by
  intro m
  induction m with
  | zero =>
    intro k j hk hj
    subst hk; subst hj
    show ell 6 5 ≤ 7
    have h := e_6_5
    omega
  | succ n ih =>
    intro k j hk hj
    have h := ih (n+6) (n+5) rfl rfl
    have hstep := ell_add_phi2 (n+6) (n+5) (by omega) (by omega)
    have ek : k = (n+6)+1 := by omega
    have ej : j = (n+5)+1 := by omega
    subst ek; subst ej
    omega

/-- **`[W11.3]`** — `ℓ(k,k−1) ≤ k+1` dla `k ≥ 6`. -/
theorem ell_diag (k : Nat) (hk : 6 ≤ k) : ell k (k-1) ≤ k + 1 := by
  have h := ell_diag_aux (k-6) k (k-1) (by omega) (by omega)
  omega

/-- `[W11.1]` w zapisie prozy: `ℓ(k,0) = k+1`.  (Przepakowanie `ell_a0`.) -/
theorem ell_col0 (k : Nat) (hk : 1 ≤ k) : ell k 0 = k + 1 := ell_a0 k hk

/-- Wniosek `[W11.3]` ⟹ `ℓ(k,k−1) ≤ ℓ(k,0)` dla `k ≥ 6` — to jest ta postać,
    której używa proza (H2 w `LEM_A_wstecz.md`). -/
theorem ell_diag_le_col0 (k : Nat) (hk : 6 ≤ k) : ell k (k-1) ≤ ell k 0 := by
  have h1 := ell_diag k hk
  have h2 := ell_col0 k (by omega)
  omega

/-! ## 3.  CZĘŚĆ B — skończone wartości z kaskady wyjątków `[W10]`

Każda z tych liczb została zweryfikowana DWIEMA niezależnymi drogami:
① rozwinięciem rekurencji w jądrze Leana (§1),
② własnym BFS po grafie ruchów `A`/`B` ze startem `(0,0)` (Python, poza repo).
Obie drogi dają te same wartości i obie zgadzają się z tabelą `[W10]`. -/

/-! ### 3a.  Baza `[W11]` -/


/-! ### 3b.  Węzły PRAWDZIWE ze zepsutym krokiem — tabela `[W10]`

| węzeł | `ℓ(a,b)` | `ℓ(a,b+1)` |  wszystkie mają przyrost `+1` |
-/

theorem ell_10_6  : ell 10 6  = 7  := e_10_6
theorem ell_13_8  : ell 13 8  = 8  := e_13_8
theorem ell_15_9  : ell 15 9  = 8  := e_15_9
theorem ell_16_10 : ell 16 10 = 8  := e_16_10
theorem ell_20_12 : ell 20 12 = 9  := e_20_12


/-! ### 3c.  Pięć wyjątków `P` — pary „przed i po kroku `A`"

`[W10]` mówi: `ℓ = 4,5,6,7,7` BEZ przyrostu, czyli `ℓ(a,b) = ℓ(a,b+1)`.
SPRAWDZONE, nie założone — obie kolumny są tu policzone osobno. -/

theorem ell_2_1 : ell 2 1 = 4 := e_2_1



/-! ## 4.  RODZINY ZE WZOREM — dwa brzegi, zamiast nieskończenie wielu węzłów

Zweryfikowane własnym BFS przed dowodzeniem: `ℓ(a,1) = a+2` — 0 naruszeń dla
`a = 2…300`; `ℓ(2,m) = m+2` — 0 naruszeń dla `m = 2…300`; okna `a+b ≤ 200/400/800`
dają identyczne wartości. -/

/-- `ℓ(1,m) = m+2` dla KAŻDEGO `m` (także `m = 0`: `ℓ(1,0) = 2`).
    Dla `m ≥ 2` B-rodzica nie ma, więc każdy krok `A` dokłada 1. -/
theorem ell_1m (m : Nat) : ell 1 m = m + 2 := by
  induction m with
  | zero => exact ell_a0 1 (by omega)
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      show ell 1 1 = 3
      exact e_1_1
    · have hs := ell_one3 1 (n+1) n rfl (by omega)
      omega

/-- **`ℓ(a,1) = a+2` dla `a ≥ 2`.**  B-rodzic węzła `(a,1)` to `(1,a−1)`,
    a oba ramiona minimum są równe `a+1`. -/
theorem ell_a1 (a : Nat) (ha : 2 ≤ a) : ell a 1 = a + 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, a = 1 + c := ⟨a-1, by omega⟩
  have h := ell_two3 (1+c) 1 0 c rfl rfl
  rw [ell_a0 (1+c) (by omega), ell_1m c] at h
  omega

private theorem ell_2m_aux : ∀ n b, b = n+2 → ell 2 b = n+4 := by
  intro n
  induction n with
  | zero =>
    intro b hb
    subst hb
    show ell 2 2 = 4
    exact e_2_2
  | succ k ih =>
    intro b hb
    have h := ih (k+2) rfl
    have hs := ell_one3 2 ((k+2)+1) (k+2) rfl (by omega)
    have hbe : b = (k+2)+1 := by omega
    subst hbe
    omega

/-- **`ℓ(2,m) = m+2` dla `m ≥ 2`.**  Dla `m > 2` B-rodzica nie ma (`m > a = 2`),
    więc `ℓ` rośnie o 1 na krok; baza `ℓ(2,2) = 4`. -/
theorem ell_2m (m : Nat) (hm : 2 ≤ m) : ell 2 m = m + 2 := by
  have h := ell_2m_aux (m-2) m (by omega)
  omega

/-! ## 5.  ŁATKI `P` i `Q` — jedenaście wartości `ℓ` (runda 2, zlecenie `kopacz`)

Wszystkie jedenaście sprawdzone MOIM BFS niezależnie od jego DP, na trzech
oknach (`a+b ≤ 200/400/800` — wartości identyczne): **zero rozbieżności**.
Żadna nie wymagała rozszerzenia drabiny z §1 — całe domknięcie już tam było. -/

/-- Łatki `P` — prawe strony. -/
theorem ell_7_3  : ell 7 3  = 7 := e_7_3
theorem ell_9_4  : ell 9 4  = 8 := e_9_4
theorem ell_10_5 : ell 10 5 = 8 := e_10_5
theorem ell_11_5 : ell 11 5 = 9 := e_11_5
theorem ell_13_7 : ell 13 7 = 9 := e_13_7

/-- Łatki `Q` — obie strony. -/
theorem ell_6_3  : ell 6 3  = 6 := e_6_3
theorem ell_4_2  : ell 4 2  = 5 := e_4_2
theorem ell_8_4  : ell 8 4  = 7 := e_8_4
theorem ell_5_3  : ell 5 3  = 6 := e_5_3
theorem ell_6_4  : ell 6 4  = 6 := e_6_4
theorem ell_12_7 : ell 12 7 = 8 := e_12_7

/-! ### 5a.  KONTROLA KRZYŻOWA — rodziny ze §4 vs drabina z §1

Gdyby `ell_a1` / `ell_2m` miały złą stałą albo sprzeczne hipotezy (twierdzenie
prawdziwe o niczym), te trzy zdania by nie przeszły: każde konfrontuje WZÓR
z wartością policzoną niezależnie w drabinie. -/





end A252864.ALemat

end

section
-- module ALematCore
/-
  A252864 — ALematCore.lean.  SZKIELET INDUKCJI WZAJEMNEJ P / C / Q.

  Cel: `core_le_dual`, czyli  `ℓ(p) ≤ ℓ(q)  ⟺  p′ ≥ φ−2`  dla `p=(a,b)`, `q=(b+1,a−b−1)`,
  `8 ≤ a`, `1 ≤ b < a`.  W układzie Leana: `L a (a+b) ≤ L (b+1) a ↔ fphi (b+1) > a`.

  TRZY ZDANIA (nazwy z prozy):
    P(a,b)  — połowa „⟸": `Hi a b → ℓ(a,b) ≤ ℓ(q)`            [LEM_A_wstecz [W2]…[W11]]
    C(c,d)  — C-LEMAT:     `¬Hi c d → ℓ(c−1,d) < ℓ(c,d)`       [LEM_A_wstecz [W5],[W8]]
    Q(a,b)  — połowa „⟹": `¬Hi a b → ℓ(q) < ℓ(a,b)`           [LEM_B_dolne [B5]]

  UFUNDOWANIE (sprawdzone wyczerpująco na `a+b ≤ 2500`, 0 zależności o niemalejącej sumie):
    P(a,b) ← C(b+1, a−b−1) [suma `a`] , C(b, a−b−1) [suma `a−1`]
    C(c,d) ← C(c, d−1)     [suma `c+d−1`] albo P(d, c−d−1) [suma `c−1`]
    Q(a,b) ← Q(a, b−1)     [suma `a+b−1`] , P(b, a−b−1)     [suma `a−1`]
  Każda zależność ma ŚCIŚLE MNIEJSZĄ sumę `a+b`.
-/

namespace A252864.ALemat

/-! ## `[W6]` — KROK GŁÓWNY POŁOWY „⟸"

Proza robi to w pięciu punktach; po zauważeniu, że `+2v₁ −v₁ +v₀ −v₀ −v₁ +v₂ = +v₂`,
zostają trzy linijki: dwa razy `C`, raz moneta `v₂`, raz ruch `B`.
**Hipoteza `Hi a b` NIE jest tu potrzebna** — służy wyłącznie do wyprowadzenia przesłanek
obu `C` (przez progi `[W2.2]`), więc stoi piętro wyżej. -/
theorem P_step (a b : Nat) (hb : 2 ≤ b) (hab : b + 2 ≤ a)
    (hC1 : ell b (a-b-1) < ell (b+1) (a-b-1))
    (hC2 : ell (b-1) (a-b-1) < ell b (a-b-1)) :
    ell a b ≤ ell (b+1) (a-b-1) := by
  have h1 : ell (b-1+1) (a-b-1+1) ≤ ell (b-1) (a-b-1) + 1 :=
    ell_add_phi2 (b-1) (a-b-1) (by omega) (by omega)
  have e1 : b-1+1 = b := by omega
  have e2 : a-b-1+1 = a-b := by omega
  rw [e1, e2] at h1
  have h2 : ell (b + (a-b)) b ≤ ell b (a-b) + 1 := ell_B b (a-b)
  have e3 : b + (a-b) = a := by omega
  rw [e3] at h2
  omega

/-! ## `[B5]` — KROK GŁÓWNY POŁOWY „⟹"

`p=(a,b)`, `q=(b+1,a−b−1)`, `y=(b,a−b)` = B-rodzic `p`.  Rozbiór po OSTATNIEJ literze
geodezji do `p`; obie gałęzie kończą się tym samym ruchem `[B4]` = `[W4]`. -/

/-- Gałąź „ostatnia litera `B`": `ℓ(p) = ℓ(y)+1`, `y = (b, a−b)`.
    `hchi` = `χ_A(b, a−b−1)`, dostarczane przez `P` na przekątnej `a−1 < a+b`. -/
theorem Q_step_B (a b : Nat) (hb : 1 ≤ b) (hba : b < a)
    (hchi : ell b (a-b) = ell b (a-b-1) + 1)
    (hlast : ell a b = ell b (a-b) + 1) :
    ell (b+1) (a-b-1) < ell a b := by
  have h := B4_move b (a-b) (by omega) (by omega) hchi
  omega

/-- Gałąź „ostatnia litera `A`": `ℓ(p) = ℓ(a,b−1)+1`, schodzi do `Q` na przekątnej `S−1`. -/
theorem Q_step_A (a b : Nat) (hb : 2 ≤ b) (hba : b < a)
    (hchi : ell b (a-b) = ell b (a-b-1) + 1)
    (hlast : ell a b = ell a (b-1) + 1)
    (hQprev : ell b (a-b) < ell a (b-1)) :
    ell (b+1) (a-b-1) < ell a b := by
  have h := B4_move b (a-b) (by omega) (by omega) hchi
  omega

/-! ## ROZBIÓR BELLMANA — „po ostatniej literze optymalnego słowa"

To jest jedyne miejsce, w którym `[W8]` i `[B5]` mówią „weź geodezję i spójrz na ostatnią
literę".  W Leanie nie ma geodezji — jest rekurencja dwóch rodziców, a rozbiór wychodzi
z `min`, bez żadnego mówienia o słowach. -/

theorem bellman_split (c d : Nat) (hd : 1 ≤ d) (hdc : d ≤ c) :
    ell c d = ell c (d-1) + 1 ∨ ell c d = ell d (c-d) + 1 := by
  rw [ell_rec_two c d hd hdc]
  rcases Nat.le_total (ell c (d-1)) (ell d (c-d)) with h | h
  · left; rw [Nat.min_eq_left h]; omega
  · right; rw [Nat.min_eq_right h]; omega


/-! ## `[W8]` — KROK C -/

theorem C_step_A (c d : Nat) (hd : 1 ≤ d)
    (hlast : ell c d = ell c (d-1) + 1)
    (hCprev : ell (c-1) (d-1) < ell c (d-1)) :
    ell (c-1) d < ell c d := by
  have h : ell (c-1) (d-1+1) ≤ ell (c-1) (d-1) + 1 := ell_A (c-1) (d-1)
  have e : d-1+1 = d := by omega
  rw [e] at h
  omega

theorem C_step_B (c d : Nat) (hd : 1 ≤ d) (hdc : d < c)
    (hlast : ell c d = ell d (c-d) + 1)
    (hP : ell d (c-d) = ell d (c-d-1) + 1) :
    ell (c-1) d < ell c d := by
  -- `(c−1, d) = B(d, c−d−1)`
  have h : ell (d + (c-d-1)) d ≤ ell d (c-d-1) + 1 := ell_B d (c-d-1)
  have e : d + (c-d-1) = c-1 := by omega
  rw [e] at h
  omega

/-- Kolumna `d = 0` — `C` zachodzi bezwarunkowo, elementarnie. -/
theorem C_col0 (c : Nat) (hc : 1 ≤ c) : ell (c-1) 0 < ell c 0 := by
  rcases Nat.eq_or_lt_of_le hc with h | h
  · have e : c = 1 := by omega
    subst e
    simp only [Nat.sub_self]
    rw [ell_00, ell_a0 1 (by omega)]
    omega
  · rw [ell_a0 (c-1) (by omega), ell_a0 c (by omega)]
    omega

end A252864.ALemat

end

section
-- module ALematGlowna
/-
  A252864 — ALematGlowna.lean.  INDUKCJA WZAJEMNA P / C / Q  →  `core_le_dual`.

  Zbiory wyjątków i łatek NIE są przepisane z prozy — są ZMIERZONE dla TEJ struktury
  dowodowej (`scratchpad/sym.py`), stabilnie na trzech oknach `a+b ≤ 60 / 150 / 400`:

    P FAŁSZYWE : (2,1) (3,2) (4,3) (5,4) (7,4)
    C FAŁSZYWE : (4,2) (6,3) (8,4) (10,5) (12,7)
    Q FAŁSZYWE : (4,2)                     ← tego `LEM_B_dolne.md [B6]` nie wymienia
    P ŁATKI    : (10,6) (13,8) (15,9) (16,10) (20,12)
    C ŁATKI    : ZERO   ← bo wszystkie 5 konsumentów `Cexc` przez gałąź `A` ma `Hi`, czyli `C` jest tam PUSTE
    Q ŁATKI    : (6,3) (8,4) (10,5) (12,7)
-/

namespace A252864.ALemat

/-! ## Zbiory wyjątków -/

def Pexc (a b : Nat) : Prop :=
  (a=2∧b=1) ∨ (a=3∧b=2) ∨ (a=4∧b=3) ∨ (a=5∧b=4) ∨ (a=7∧b=4)
def Cexc (c d : Nat) : Prop :=
  (c=4∧d=2) ∨ (c=6∧d=3) ∨ (c=8∧d=4) ∨ (c=10∧d=5) ∨ (c=12∧d=7)
def Qexc (a b : Nat) : Prop := (a=4∧b=2)

/-! ## Trzy zdania indukcji -/

def PP (a b : Nat) : Prop := Hi a b → ell a b ≤ ell (b+1) (a-b-1)
def CC (c d : Nat) : Prop := ¬ Hi c d → ell (c-1) d < ell c d
def QQ (a b : Nat) : Prop := ¬ Hi a b → ell (b+1) (a-b-1) < ell a b

/-! ## Dodatkowy próg: przekątna `c = d+1` jest zawsze „wysoka"

Potrzebny, żeby w gałęzi `B` kroku `C` zagwarantować `c ≥ d+2`, a stąd `1 ≤ c−d−1`. -/
theorem hi_succ_diag (d : Nat) (hd : 1 ≤ d) : Hi (d+1) d := by
  obtain ⟨t, rfl⟩ : ∃ t, d = t+1 := ⟨d-1, by omega⟩
  simp only [Hi, Nat.pow_two]
  have e1 : (t+1+1+1) * (t+1+1+1) = t*t + 6*t + 9 := by grind
  have e2 : (t+1+1 + 2*(t+1) + 3) * (t+1+1 + 2*(t+1) + 3) = 9*(t*t) + 42*t + 49 := by grind
  omega

/-! ## KROK `C` -/

theorem CC_of_ih (c d : Nat) (hc : 1 ≤ c) (hne : ¬ Cexc c d)
    (ihP : ∀ a' b', a'+b' < c+d → 1 ≤ b' → b' < a' → ¬ Pexc a' b' → PP a' b')
    (ihC : ∀ c' d', c'+d' < c+d → 1 ≤ c' → ¬ Cexc c' d' → CC c' d') : CC c d := by
  intro hnHi
  have hdc : d < c := not_hi_lt c d hnHi
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · subst hd0; exact C_col0 c hc
  · -- `d ≥ 1`, `d < c`
    rcases Nat.le_total (ell d (c-d)) (ell c (d-1)) with hbr | hbr
    · -- 🅑 gałąź `B`:  `ℓ(c,d) = ℓ(d, c−d) + 1`
      have hlast : ell c d = ell d (c-d) + 1 := by
        rw [ell_rec_two c d hd1 (Nat.le_of_lt hdc), Nat.min_eq_right hbr]; omega
      -- `c ≥ d+2`, bo `c = d+1` ma `Hi` (sprzeczność z `¬Hi`)
      have hcd2 : d + 2 ≤ c := by
        rcases Nat.lt_or_ge (d+1) c with h | h
        · omega
        · exfalso
          have : c = d + 1 := by omega
          subst this
          exact hnHi (hi_succ_diag d hd1)
      -- `hP` = `χ_A(d, c−d−1)`
      have hP : ell d (c-d) = ell d (c-d-1) + 1 := by
        rcases Nat.lt_or_ge d (c-d) with hno | hyes
        · -- brak B-rodzica węzła `(d, c−d)` — rekurencja jednoramienna, za darmo
          have := ell_rec_one d (c-d) (by omega) hno
          omega
        · -- B-rodzic istnieje: potrzeba `P(d, c−d−1)`
          have hHiu : Hi d (c-d-1) := not_hi_B_branch c d hdc hnHi
          have hPexc : ¬ Pexc d (c-d-1) := by
            intro hp
            apply hne
            rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;>
              simp only [Cexc] <;> omega
          have hPP := ihP d (c-d-1) (by omega) (by omega) (by omega) hPexc
          have hle := hPP hHiu
          -- `q` dla węzła `(d, c−d−1)` to `(c−d, d−(c−d))`
          have e1 : c-d-1+1 = c-d := by omega
          have e2 : d - (c-d-1) - 1 = d - (c-d) := by omega
          rw [e1, e2] at hle
          have hrec := ell_rec_two d (c-d) (by omega) hyes
          rw [Nat.min_eq_left hle] at hrec
          omega
      exact C_step_B c d hd1 hdc hlast hP
    · -- 🅐 gałąź `A`:  `ℓ(c,d) = ℓ(c,d−1) + 1`
      have hlast : ell c d = ell c (d-1) + 1 := by
        rw [ell_rec_two c d hd1 (Nat.le_of_lt hdc), Nat.min_eq_left hbr]; omega
      have hnHi' : ¬ Hi c (d-1) := not_hi_A c d hd1 hnHi
      -- `(c, d−1) ∈ Cexc`  ⟹  `(c,d) ∈ {(4,3),(6,4),(8,5),(10,6),(12,8)}`, a tam `Hi` ZACHODZI
      have hne' : ¬ Cexc c (d-1) := by
        intro hcx
        apply hnHi
        rcases hcx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
        · obtain ⟨e,f⟩ : c = 4 ∧ d = 3 := by omega
          subst e; subst f; simp only [Hi]; decide
        · obtain ⟨e,f⟩ : c = 6 ∧ d = 4 := by omega
          subst e; subst f; simp only [Hi]; decide
        · obtain ⟨e,f⟩ : c = 8 ∧ d = 5 := by omega
          subst e; subst f; simp only [Hi]; decide
        · obtain ⟨e,f⟩ : c = 10 ∧ d = 6 := by omega
          subst e; subst f; simp only [Hi]; decide
        · obtain ⟨e,f⟩ : c = 12 ∧ d = 8 := by omega
          subst e; subst f; simp only [Hi]; decide
      have hCC := ihC c (d-1) (by omega) hc hne'
      exact C_step_A c d hd1 hlast (hCC hnHi')

/-! ## KROK `P`  —  `[W6]` + rodzina resztkowa `[W11]` + łatki kaskady `[W10]`

`PP a b` = połowa „⟸": `Hi a b → ℓ(a,b) ≤ ℓ(q)`, `q = (b+1, a−b−1)`.

Rozbiór dokładnie taki, jak w `LEM_A_wstecz.md`:
  · `b = 1`   — przesłanka `Hi a 1` jest FAŁSZYWA dla `a ≥ 3` (`not_hi_b1`),
                a `a = 2` to wyjątek `Pexc (2,1)`.  Krok PUSTY, nie „pominięty".
  · `a = b+1` — rodzina `[W11]`: `q = (b+1, 0)`, teza to `ℓ(k,k−1) ≤ ℓ(k,0)`
                (`ell_diag_le_col0`, próg `k ≥ 6`); `b = 2,3,4` to wyjątki `Pexc`.
  · `a ≥ b+2` — `P_step` z DWOMA `C`; przesłanki obu przez `hi_iff_I1` + `I1_not_hi`
                (`[W2.2]`) i `I1_not_hi_pred` (`[W6.2]`).
  · ŁATKI — pięć węzłów, w których któreś `C` trafia w `Cexc`; tam wartości `ell`
    są wypisane w `ALematBazy` (drabina w jądrze, BEZ `native_decide`). -/

theorem PP_of_ih (a b : Nat) (hb : 1 ≤ b) (hba : b < a) (hne : ¬ Pexc a b)
    (ihC : ∀ c' d', c'+d' < a+b → 1 ≤ c' → ¬ Cexc c' d' → CC c' d') : PP a b := by
  intro hHi
  rcases Nat.lt_or_ge b 2 with hb1 | hb2
  · -- `b = 1`
    have hbe : b = 1 := by omega
    subst hbe
    rcases Nat.lt_or_ge a 3 with ha3 | ha3
    · exfalso
      have hae : a = 2 := by omega
      subst hae
      exact hne (Or.inl ⟨rfl, rfl⟩)
    · exact absurd hHi (not_hi_b1 a ha3)
  · rcases Nat.lt_or_ge a (b+2) with hab1 | hab2
    · -- `a = b+1` — rodzina resztkowa `[W11]`
      have hae : a = b + 1 := by omega
      subst hae
      have hb5 : 6 ≤ b + 1 := by
        rcases (show b = 2 ∨ b = 3 ∨ b = 4 ∨ 6 ≤ b + 1 from by omega) with h|h|h|h
        · exact absurd (show Pexc (b+1) b from Or.inr (Or.inl ⟨by omega, h⟩)) hne
        · exact absurd (show Pexc (b+1) b from Or.inr (Or.inr (Or.inl ⟨by omega, h⟩))) hne
        · exact absurd (show Pexc (b+1) b from
            Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h⟩)))) hne
        · exact h
      have hd := ell_diag_le_col0 (b+1) hb5
      have e1 : b + 1 - 1 = b := by omega
      have e2 : b + 1 - b - 1 = 0 := by omega
      rw [e1] at hd
      rw [e2]
      exact hd
    · -- `a ≥ b+2`
      have hI1 : I1 (b+1) (a-b-1) := (hi_iff_I1 a b hba).mp hHi
      by_cases hx1 : Cexc (b+1) (a-b-1)
      · -- pierwsze `C` trafia w `Cexc`
        rcases hx1 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
        · -- `(a,b) = (6,3)`: przesłanka `Hi 6 3` FAŁSZYWA
          exfalso
          have hbe : b = 3 := by omega
          have hae : a = 6 := by omega
          subst hbe; subst hae
          exact absurd hHi (by simp only [Hi]; decide)
        · -- `(a,b) = (9,5)`: `Hi 9 5` FAŁSZYWA
          exfalso
          have hbe : b = 5 := by omega
          have hae : a = 9 := by omega
          subst hbe; subst hae
          exact absurd hHi (by simp only [Hi]; decide)
        · -- `(a,b) = (12,7)`: `Hi 12 7` FAŁSZYWA
          exfalso
          have hbe : b = 7 := by omega
          have hae : a = 12 := by omega
          subst hbe; subst hae
          exact absurd hHi (by simp only [Hi]; decide)
        · -- `(a,b) = (15,9)`: ŁATKA, wartości z `ALematBazy`
          have hbe : b = 9 := by omega
          have hae : a = 15 := by omega
          subst hbe; subst hae
          have v1 := ell_15_9
          have v2 := ell_10_5
          show ell 15 9 ≤ ell 10 5
          omega
        · -- `(a,b) = (19,11)`: `Hi 19 11` FAŁSZYWA
          exfalso
          have hbe : b = 11 := by omega
          have hae : a = 19 := by omega
          subst hbe; subst hae
          exact absurd hHi (by simp only [Hi]; decide)
      · by_cases hx2 : Cexc b (a-b-1)
        · -- drugie `C` trafia w `Cexc`
          rcases hx2 with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
          · -- `(a,b) = (7,4)` — to jest wyjątek `Pexc`, wykluczony hipotezą
            exfalso
            have hbe : b = 4 := by omega
            have hae : a = 7 := by omega
            subst hbe; subst hae
            exact hne (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
          · -- `(a,b) = (10,6)`: ŁATKA
            have hbe : b = 6 := by omega
            have hae : a = 10 := by omega
            subst hbe; subst hae
            have v1 := ell_10_6
            have v2 := ell_7_3
            show ell 10 6 ≤ ell 7 3
            omega
          · -- `(a,b) = (13,8)`: ŁATKA
            have hbe : b = 8 := by omega
            have hae : a = 13 := by omega
            subst hbe; subst hae
            have v1 := ell_13_8
            have v2 := ell_9_4
            show ell 13 8 ≤ ell 9 4
            omega
          · -- `(a,b) = (16,10)`: ŁATKA
            have hbe : b = 10 := by omega
            have hae : a = 16 := by omega
            subst hbe; subst hae
            have v1 := ell_16_10
            have v2 := ell_11_5
            show ell 16 10 ≤ ell 11 5
            omega
          · -- `(a,b) = (20,12)`: ŁATKA
            have hbe : b = 12 := by omega
            have hae : a = 20 := by omega
            subst hbe; subst hae
            have v1 := ell_20_12
            have v2 := ell_13_7
            show ell 20 12 ≤ ell 13 7
            omega
        · -- KROK OGÓLNY `[W6]`
          have hC1p : ¬ Hi (b+1) (a-b-1) := I1_not_hi _ _ hI1
          have hC2p : ¬ Hi b (a-b-1) := by
            have h := I1_not_hi_pred (b+1) (a-b-1) (by omega) hI1
            have e : b + 1 - 1 = b := by omega
            rw [e] at h
            exact h
          have hC1 := ihC (b+1) (a-b-1) (by omega) (by omega) hx1 hC1p
          have hC2 := ihC b (a-b-1) (by omega) (by omega) hx2 hC2p
          have e : b + 1 - 1 = b := by omega
          rw [e] at hC1
          exact P_step a b hb2 hab2 hC1 hC2

/-! ## KROK `Q`  —  `[B5]` + baza `b = 1` `[B6.1]` + cztery łatki `[B6.2]`

`QQ a b` = połowa „⟹": `¬Hi a b → ℓ(q) < ℓ(a,b)`.

  · `a = b+1` jest NIEOSIĄGALNE (`hi_succ_diag`) ⇒ zawsze `a ≥ b+2`.
  · `b = 1`   — wzory jawne `ℓ(a,1) = a+2` i `ℓ(2,m) = m+2` (`[B6.1]`).
  · ogólnie   — `χ_A(b, a−b−1)` z `P` (albo za darmo, gdy `q` nie ma B-rodzica),
                potem rozbiór Bellmana po ostatniej literze: `Q_step_A` / `Q_step_B`.
  · ŁATKI — cztery węzły, w których `P(b, a−b−1)` trafia w `Pexc`; piąty
    (`(4,2)`) to wyjątek `Qexc`, wykluczony hipotezą. -/

theorem QQ_of_ih (a b : Nat) (hb : 1 ≤ b) (hba : b < a) (hne : ¬ Qexc a b)
    (ihP : ∀ a' b', a'+b' < a+b → 1 ≤ b' → b' < a' → ¬ Pexc a' b' → PP a' b')
    (ihQ : ∀ a' b', a'+b' < a+b → 1 ≤ b' → b' < a' → ¬ Qexc a' b' → QQ a' b') : QQ a b := by
  intro hnHi
  -- `a = b+1` ma `Hi` (przekątna), więc `a ≥ b+2`
  have hab2 : b + 2 ≤ a := by
    rcases Nat.lt_or_ge (b+1) a with h | h
    · omega
    · exfalso
      have he : a = b + 1 := by omega
      subst he
      exact hnHi (hi_succ_diag b hb)
  rcases Nat.lt_or_ge b 2 with hb1 | hb2
  · -- `b = 1` — `[B6.1]`
    have hbe : b = 1 := by omega
    subst hbe
    rcases Nat.lt_or_ge a 4 with ha4 | ha4
    · have hae : a = 3 := by omega
      subst hae
      have v1 := ell_2_1
      have v2 := ell_a1 3 (by omega)
      show ell 2 1 < ell 3 1
      omega
    · have h2 := ell_2m (a-1-1) (by omega)
      have hA := ell_a1 a (by omega)
      show ell 2 (a-1-1) < ell a 1
      omega
  · -- `b ≥ 2`
    by_cases hpx : Pexc b (a-b-1)
    · rcases hpx with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
      · -- `(a,b) = (4,2)` — wyjątek `Qexc`
        exfalso
        have hbe : b = 2 := by omega
        have hae : a = 4 := by omega
        subst hbe; subst hae
        exact hne ⟨rfl, rfl⟩
      · -- `(a,b) = (6,3)`: ŁATKA
        have hbe : b = 3 := by omega
        have hae : a = 6 := by omega
        subst hbe; subst hae
        have v1 := ell_4_2
        have v2 := ell_6_3
        show ell 4 2 < ell 6 3
        omega
      · -- `(a,b) = (8,4)`: ŁATKA
        have hbe : b = 4 := by omega
        have hae : a = 8 := by omega
        subst hbe; subst hae
        have v1 := ell_5_3
        have v2 := ell_8_4
        show ell 5 3 < ell 8 4
        omega
      · -- `(a,b) = (10,5)`: ŁATKA
        have hbe : b = 5 := by omega
        have hae : a = 10 := by omega
        subst hbe; subst hae
        have v1 := ell_6_4
        have v2 := ell_10_5
        show ell 6 4 < ell 10 5
        omega
      · -- `(a,b) = (12,7)`: ŁATKA
        have hbe : b = 7 := by omega
        have hae : a = 12 := by omega
        subst hbe; subst hae
        have v1 := ell_8_4
        have v2 := ell_12_7
        show ell 8 4 < ell 12 7
        omega
    · -- KROK OGÓLNY `[B5]`
      have hchi : ell b (a-b) = ell b (a-b-1) + 1 := by
        rcases Nat.lt_or_ge b (a-b) with hno | hyes
        · -- `q` nie ma B-rodzica — rekurencja jednoramienna, za darmo
          have h := ell_rec_one b (a-b) (by omega) hno
          omega
        · -- B-rodzic istnieje: potrzeba `P(b, a−b−1)` (przekątna `a−1 < a+b`)
          have hHiu : Hi b (a-b-1) := not_hi_B_branch a b hba hnHi
          have hPP := ihP b (a-b-1) (by omega) (by omega) (by omega) hpx
          have hle := hPP hHiu
          have e1 : a - b - 1 + 1 = a - b := by omega
          have e2 : b - (a-b-1) - 1 = b - (a-b) := by omega
          rw [e1, e2] at hle
          have hrec := ell_rec_two b (a-b) (by omega) hyes
          rw [Nat.min_eq_left hle] at hrec
          omega
      rcases bellman_split a b hb (Nat.le_of_lt hba) with hA | hB
      · -- ostatnia litera `A` — schodzi do `Q` na przekątnej `S−1`
        have hnHi' : ¬ Hi a (b-1) := not_hi_A a b hb hnHi
        have hQx : ¬ Qexc a (b-1) := by
          intro hq
          obtain ⟨q1, q2⟩ := hq
          omega
        have hQprev := ihQ a (b-1) (by omega) (by omega) (by omega) hQx hnHi'
        have e1 : b - 1 + 1 = b := by omega
        have e2 : a - (b-1) - 1 = a - b := by omega
        rw [e1, e2] at hQprev
        exact Q_step_A a b hb2 hba hchi hA hQprev
      · -- ostatnia litera `B`
        exact Q_step_B a b hb hba hchi hB

/-! ## INDUKCJA WZAJEMNA — jedno twierdzenie po sumie `a+b`

Ufundowanie (`[W8]`, sprawdzone wyczerpująco na `a+b ≤ 2500`):
  `P(a,b) ← C(b+1,a−b−1)` [suma `a`] , `C(b,a−b−1)` [suma `a−1`]
  `C(c,d) ← C(c,d−1)` [suma `c+d−1`] , `P(d,c−d−1)` [suma `c−1`]
  `Q(a,b) ← Q(a,b−1)` [suma `a+b−1`] , `P(b,a−b−1)` [suma `a−1`]
Każda ŚCIŚLE mniejsza — dlatego wystarczy zwykła indukcja po `S` z tezą „dla sum `≤ S`". -/

theorem PCQ : ∀ S : Nat,
    (∀ a b, a+b ≤ S → 1 ≤ b → b < a → ¬ Pexc a b → PP a b) ∧
    (∀ c d, c+d ≤ S → 1 ≤ c → ¬ Cexc c d → CC c d) ∧
    (∀ a b, a+b ≤ S → 1 ≤ b → b < a → ¬ Qexc a b → QQ a b) := by
  intro S
  induction S with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab hb hba _; exact absurd hb (by omega)
    · intro c d hcd hc _; exact absurd hc (by omega)
    · intro a b hab hb hba _; exact absurd hb (by omega)
  | succ n ih =>
    obtain ⟨ihP, ihC, ihQ⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab hb hba hne
      rcases Nat.lt_or_ge (a+b) (n+1) with h | h
      · exact ihP a b (by omega) hb hba hne
      · exact PP_of_ih a b hb hba hne
          (fun c' d' hlt hc' hne' => ihC c' d' (by omega) hc' hne')
    · intro c d hcd hc hne
      rcases Nat.lt_or_ge (c+d) (n+1) with h | h
      · exact ihC c d (by omega) hc hne
      · exact CC_of_ih c d hc hne
          (fun a' b' hlt hb' hba' hne' => ihP a' b' (by omega) hb' hba' hne')
          (fun c' d' hlt hc' hne' => ihC c' d' (by omega) hc' hne')
    · intro a b hab hb hba hne
      rcases Nat.lt_or_ge (a+b) (n+1) with h | h
      · exact ihQ a b (by omega) hb hba hne
      · exact QQ_of_ih a b hb hba hne
          (fun a' b' hlt hb' hba' hne' => ihP a' b' (by omega) hb' hba' hne')
          (fun a' b' hlt hb' hba' hne' => ihQ a' b' (by omega) hb' hba' hne')

theorem PP_all (a b : Nat) (hb : 1 ≤ b) (hba : b < a) (hne : ¬ Pexc a b) : PP a b :=
  (PCQ (a+b)).1 a b (Nat.le_refl _) hb hba hne

theorem QQ_all (a b : Nat) (hb : 1 ≤ b) (hba : b < a) (hne : ¬ Qexc a b) : QQ a b :=
  (PCQ (a+b)).2.2 a b (Nat.le_refl _) hb hba hne

/-! ## KONKLUZJA — `core_le_dual` w układzie prozy

Wszystkie wyjątki `Pexc` mają `a ≤ 7`, a jedyny `Qexc` ma `a = 4`; próg `a ≥ 8`
z A-lematu jest DOKŁADNIE końcem kaskady `[W10]`, więc przy `8 ≤ a` obie listy
są puste i obie połowy są dostępne bez wyjątku. -/

theorem core_le_dual_ell (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) (hba : b < a) :
    (ell a b ≤ ell (b+1) (a-b-1) ↔ Hi a b) := by
  have hPe : ¬ Pexc a b := by
    intro h
    rcases h with ⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩|⟨h1,_⟩ <;> omega
  have hQe : ¬ Qexc a b := by
    intro h
    obtain ⟨h1,_⟩ := h
    omega
  constructor
  · intro hle
    rcases Nat.lt_or_ge (5*(a+1)^2) ((a+2*b+3)^2) with hlt | hge
    · exact hlt
    · exfalso
      have hnHi : ¬ Hi a b := Nat.not_lt.mpr hge
      have h := QQ_all a b hb hba hQe hnHi
      omega
  · intro hHi
    exact PP_all a b hb hba hPe hHi

end A252864.ALemat

end

section
-- module ALemat
/-
  A252864 — ALemat.lean.   A-LEMAT: kiedy krok `A` zwiększa numer pokolenia.
  , domknięcie `core_le_dual` 24.08.2026 (F1b).
  Lean 4.34.0-rc2, BEZ Mathlib.

  TEZA (ze zlecenia):  dla `a ≥ 8`, `b ≥ 1`
      l(a, b+1) = l(a, b) + 1   ↔   (a+2b+3)² > 5(a+1)²
  w układzie `(a,b) = (j, k−j)`, gdzie `(j,k)` jest węzłem drzewa Kimberlinga.

  CO TEN PLIK ROBI:
    ① definicje i ogniwa ①/② są w `ALematDef.lean` (rozcięcie 24.08 — patrz tam);
    ② ogniwo ③ (`core_le_dual`) — DOMKNIĘTE 24.08.2026 przez `core_le_dual_ell`
       z `ALematGlowna.lean` (indukcja wzajemna P/C/Q po sumie `a+b`);
    ③ A-lemat złożony z ② i ③.
  Kontrole maszynowe (`native_decide`) są w OSOBNYM pliku `ALematCheck.lean`.
-/

namespace A252864.ALemat


/-! ## 6.  OGNIWO ③ — DOMKNIĘTE 24.08.2026.  Przypadek `1 ≤ b ≤ a−1`

Tu B-rodzic ISTNIEJE i jest równy `(b+1, a)`, bo `(a+b+1) − a = b+1`.
Z `L_step_two`:  `L a (a+b+1) = 1 + min (L a (a+b)) (L (b+1) a)`,
więc krok A zwiększa `L` o 1 **dokładnie wtedy**, gdy `L a (a+b) ≤ L (b+1) a`.
Cały ciężar A-lematu siedzi więc w JEDNEJ nierówności między dwiema wartościami `L`. -/

/-- **OGNIWO ③ — UDOWODNIONE** (24.08.2026, `sorry` zdjęty).

    Słownie: **czy koszt dojścia do `(a, a+b)` jest ≤ kosztowi dojścia do `(b+1, a)`
    — rozstrzyga to próg Wythoffa węzła `(b+1, a)`.**

    DOWÓD: `ALematGlowna.core_le_dual_ell` — indukcja wzajemna P/C/Q po sumie `a+b`
    (`LEM_A_wstecz.md [W2]–[W11]` dla „⟸" i `LEM_B_dolne.md [B4]–[B6]` dla „⟹"),
    z kaskadą wyjątków `[W10]` domkniętą wartościami z `ALematBazy` (drabina w jądrze).
    Tutaj zostaje wyłącznie przejście układu współrzędnych:
      `ell a b = L a (a+b)` oraz `ell (b+1) (a−b−1) = L (b+1) a` (bo `(b+1)+(a−b−1) = a`),
    i `Hi a b ↔ fphi (b+1) > a` przez `ineq_iff_beatty_dual` (ogniwo ①b).

    ⚠️ Próg `8 ≤ a` jest CIASNY, nie ostrożnościowy: pod nim leżą wszystkie wyjątki
    kaskady (`Pexc`: `a ≤ 7`, `Qexc`: `a = 4`) i teza PADA w dokładnie 6 punktach.

    STATUS EMPIRYCZNY (kontrola rachunku, nie przesłanka) — trzy okna:
    `M=400` → 19 680 par, `M=800` → 79 380, `M=1300` → 210 255. **Zero niezgodności
    w każdym oknie.**  Rozkład NIEZDEGENEROWANY (dla `a<60`: 659 razy TAK, 1031 razy NIE),
    więc „0 niezgodności" nie znaczy „zawsze fałsz = zawsze fałsz". -/
theorem core_le_dual (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) (hba : b < a) :
    (L a (a+b) ≤ L (b+1) a ↔ fphi (b+1) > a) := by
  have h := core_le_dual_ell a b ha hb hba
  have e : (b+1) + (a-b-1) = a := by omega
  simp only [ell, e] at h
  rw [h]
  exact ineq_iff_beatty_dual a b (Nat.le_of_lt hba)

/-- To samo w postaci pierwotnej (przez próg `⌊(a+1)φ⌋`).
    Wyprowadzone z `core_le_dual`, BEZ własnego `sorry`. -/
theorem core_le (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) (hba : b < a) :
    (L a (a+b) ≤ L (b+1) a ↔ fphi (a+1) ≤ a + b + 1) := by
  rw [core_le_dual a b ha hb hba, beatty_forms_agree a b (Nat.le_of_lt hba)]

/-- Przypadek `1 ≤ b ≤ a−1`, wyprowadzony Z `core_le` W CAŁOŚCI (bez własnego `sorry`). -/
theorem A_lemat_case_b_lt_a (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) (hba : b < a) :
    (L a (a+b+1) = L a (a+b) + 1 ↔ (a + 2*b + 3)^2 > 5*(a+1)^2) := by
  cases a with
  | zero => omega
  | succ j =>
    have h1 : (j+1) < (j+1)+b+1 := by omega
    have h2 : (j+1)+b+1 ≤ 2*(j+1) := by omega
    have hstep := L_step_two j ((j+1)+b+1) h1 h2
    have he : (j+1)+b+1-1 = (j+1)+b := by omega
    have he2 : (j+1)+b+1-(j+1) = b+1 := by omega
    rw [he, he2] at hstep
    rw [hstep, ineq_iff_beatty]
    rw [← core_le (j+1) b ha hb hba]
    constructor
    · intro h
      have := Nat.min_le_left (L (j+1) ((j+1)+b)) (L (b+1) (j+1))
      have := Nat.min_le_right (L (j+1) ((j+1)+b)) (L (b+1) (j+1))
      omega
    · intro h
      have : min (L (j+1) ((j+1)+b)) (L (b+1) (j+1)) = L (j+1) ((j+1)+b) :=
        Nat.min_eq_left h
      omega

/-! ## 7.  A-LEMAT — teza główna, złożona z ② i ③ -/

/-- **A-LEMAT.**  Dla `a ≥ 8`, `b ≥ 1`, w układzie `(a,b) = (j, k−j)`:
    krok `A` zwiększa numer pokolenia o 1 ⟺ `(a+2b+3)² > 5(a+1)²`.

    Zależy WYŁĄCZNIE od `core_le` (ogniwo ③).  Ogniwa ① i ② są udowodnione. -/
theorem A_lemat (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) :
    (L a (a+b+1) = L a (a+b) + 1 ↔ (a + 2*b + 3)^2 > 5*(a+1)^2) := by
  rcases Nat.lt_or_ge b a with h | h
  · exact A_lemat_case_b_lt_a a b ha hb h
  · exact A_lemat_case_b_ge_a a b ha h

/-! ## 8.  KONTROLA UJEMNA — teza w ZŁYM układzie współrzędnych jest FAŁSZEM

Do 22.08 repo zapisywało A-lemat w układzie `(a,b) = (j,k)`.  Zmierzone (BFS, `j,k ≤ 400`):
**30 177 kontrprzykładów na 77 028 węzłów** — wobec ZERA w układzie `(j, k−j)`.
Najmniejszy świadek to `(j,k) = (8,9)`: nierówność w złym układzie mówi TAK
(`(8+2·9+3)² = 841 > 405`), a `L` przy kroku A nie rośnie — ONO SPADA, `10 → 9`. -/

end A252864.ALemat

end

section
-- module MostL
/-
  A252864 — MostL.lean.  MOST `Seq.IsShortest` ⟷ `ALemat.L`.
  Lean 4.34.0-rc2, BEZ Mathlib.

  PO CO TEN PLIK ISTNIEJE
  `Sequence.lean:160` (`Seq.A_lemma`, luka S4) i `ALemat.lean:279`
  (`ALemat.core_le_dual`, luka S1) to — wbrew inwentarzowi — NIE SĄ dwie
  niezależne luki.  `ALemat.A_lemat` mówi DOKŁADNIE to samo co `Seq.A_lemma`,
  tylko o funkcji OBLICZALNEJ `L` zamiast o relacji `IsShortest`.
  Brakowało jedynie MOSTU między tymi dwoma językami — i tego mostu nie było
  w repo nigdzie (`T2dev` buduje most do `Repr`/`cost`, nie do `L`).

  Ten plik most buduje i domyka W CAŁOŚCI, bez `sorry` i bez `native_decide`:
    · `reach_L`        : `j ≤ k → ReachableBy (j,k) (L j k)`      (górne ograniczenie)
    · `L_le_of_reach`  : `ReachableBy p m → L p.1 p.2 ≤ m`        (dolne ograniczenie)
    · `L_eq_of_shortest`: `IsShortest p n → L p.1 p.2 = n`        (most)
    · `A_lemma`        : teza S4, wyprowadzona z `ALemat.A_lemat`

  ⚠️ UCZCIWIE: `A_lemma` tutaj NIE JEST wolne od `sorryAx` — dziedziczy go po
  `ALemat.core_le_dual` (S1).  Ten plik NIE zamyka S4.  Dowodzi czegoś innego
  i sprawdzalnego maszynowo: **S4 = S1 + most, a most jest zamknięty.**
-/

namespace A252864.MostL

open A252864.Tree
open A252864.Seq
open A252864.ALemat

/-! ## 1.  Węzeł `(0,k)` jest osiągalny w dokładnie `k` krokach `A`. -/

theorem reach_zero : ∀ k : Nat, ReachableBy (0, k) k
  | 0 => rfl
  | k + 1 => ⟨(0, k), reach_zero k, Or.inl rfl⟩

/-! ## 2.  GÓRNE OGRANICZENIE — `L` jest osiągalne.

Indukcja silna po `k` (ta sama miara terminacji, której używa definicja `L`). -/

theorem reach_L : ∀ (k j : Nat), j ≤ k → ReachableBy (j, k) (L j k) := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro j hjk
    cases j with
    | zero =>
      have e : L 0 k = k := by rw [L]
      rw [e]
      exact reach_zero k
    | succ i =>
      by_cases h1 : k ≤ i + 1
      · -- wtedy `k = i+1`, bo `i+1 ≤ k`
        have hk : k = i + 1 := Nat.le_antisymm h1 hjk
        subst hk
        have e : L (i + 1) (i + 1) = i + 2 := by rw [L]; simp
        rw [e]
        refine ⟨(0, i + 1), reach_zero (i + 1), Or.inr ?_⟩
        simp [childB]
      · by_cases h2 : k ≤ 2 * (i + 1)
        · have hs := L_step_two i k (by omega) h2
          rcases Nat.le_total (L (i + 1) (k - 1)) (L (k - (i + 1)) (i + 1)) with hm | hm
          · have hmin : min (L (i + 1) (k - 1)) (L (k - (i + 1)) (i + 1))
                = L (i + 1) (k - 1) := Nat.min_eq_left hm
            rw [hs, hmin]
            have hrec := ih (k - 1) (by omega) (i + 1) (by omega)
            have hcomm : 1 + L (i + 1) (k - 1) = L (i + 1) (k - 1) + 1 := by omega
            rw [hcomm]
            refine ⟨(i + 1, k - 1), hrec, Or.inl ?_⟩
            have : k - 1 + 1 = k := by omega
            simp [childA, this]
          · have hmin : min (L (i + 1) (k - 1)) (L (k - (i + 1)) (i + 1))
                = L (k - (i + 1)) (i + 1) := Nat.min_eq_right hm
            rw [hs, hmin]
            have hrec := ih (i + 1) (by omega) (k - (i + 1)) (by omega)
            have hcomm : 1 + L (k - (i + 1)) (i + 1) = L (k - (i + 1)) (i + 1) + 1 := by omega
            rw [hcomm]
            refine ⟨(k - (i + 1), i + 1), hrec, Or.inr ?_⟩
            have : k - (i + 1) + (i + 1) = k := by omega
            simp [childB, this]
        · have hs := L_step_no_B i k (by omega)
          rw [hs]
          have hrec := ih (k - 1) (by omega) (i + 1) (by omega)
          have hcomm : 1 + L (i + 1) (k - 1) = L (i + 1) (k - 1) + 1 := by omega
          rw [hcomm]
          refine ⟨(i + 1, k - 1), hrec, Or.inl ?_⟩
          have : k - 1 + 1 = k := by omega
          simp [childA, this]

/-! ## 3.  DOLNE OGRANICZENIE — `L` nie przecenia żadnej ścieżki.

Dwa lematy o pojedynczym kroku, potem indukcja po długości ścieżki. -/

/-- Krok `A`: `(j,k) → (j,k+1)`. -/
theorem L_A_le (j k : Nat) (h : j ≤ k) : L j (k + 1) ≤ 1 + L j k := by
  cases j with
  | zero =>
    have e0 : L 0 (k + 1) = k + 1 := by rw [L]
    have e1 : L 0 k = k := by rw [L]
    omega
  | succ i =>
    by_cases h2 : k + 1 ≤ 2 * (i + 1)
    · have hs := L_step_two i (k + 1) (by omega) h2
      have he : k + 1 - 1 = k := by omega
      rw [he] at hs
      have hmin := Nat.min_le_left (L (i + 1) k) (L (k + 1 - (i + 1)) (i + 1))
      omega
    · have hs := L_step_no_B i (k + 1) (by omega)
      have he : k + 1 - 1 = k := by omega
      rw [he] at hs
      omega

/-- Krok `B`: `(j,k) → (k, j+k)`. -/
theorem L_B_le (j k : Nat) (h : j ≤ k) : L k (j + k) ≤ 1 + L j k := by
  cases k with
  | zero =>
    have hj : j = 0 := by omega
    subst hj
    simp only [Nat.zero_add]
    omega
  | succ i =>
    cases j with
    | zero =>
      have e1 : L (i + 1) (0 + (i + 1)) = i + 2 := by
        have hz : 0 + (i + 1) = i + 1 := by omega
        rw [hz, L]; simp
      have e2 : L 0 (i + 1) = i + 1 := by rw [L]
      omega
    | succ jj =>
      have hs := L_step_two i (jj + 1 + (i + 1)) (by omega) (by omega)
      have he : jj + 1 + (i + 1) - (i + 1) = jj + 1 := by omega
      rw [he] at hs
      have hmin := Nat.min_le_right (L (i + 1) (jj + 1 + (i + 1) - 1)) (L (jj + 1) (i + 1))
      omega

theorem L_le_of_reach : ∀ (m : Nat) (p : Node), ReachableBy p m → L p.1 p.2 ≤ m := by
  intro m
  induction m with
  | zero =>
    intro p h
    have hp : p = (0, 0) := h
    subst hp
    have e : L 0 0 = 0 := by rw [L]
    simpa using Nat.le_of_eq e
  | succ m ih =>
    intro p h
    obtain ⟨q, hq, hc⟩ := h
    have hqle : q.1 ≤ q.2 := invariant_j_le_k q m hq
    have hih := ih q hq
    rcases hc with rfl | rfl
    · have hstep := L_A_le q.1 q.2 hqle
      show L q.1 (q.2 + 1) ≤ m + 1
      omega
    · have hstep := L_B_le q.1 q.2 hqle
      show L q.2 (q.1 + q.2) ≤ m + 1
      omega

/-! ## 4.  MOST -/

/-- **MOST.**  Najkrótsza droga w drzewie jest DOKŁADNIE wartością `ALemat.L`. -/
theorem L_eq_of_shortest (p : Node) (n : Nat) (h : IsShortest p n) : L p.1 p.2 = n := by
  obtain ⟨hr, hmin⟩ := h
  have h1 : L p.1 p.2 ≤ n := L_le_of_reach n p hr
  have hle : p.1 ≤ p.2 := invariant_j_le_k p n hr
  rcases Nat.lt_or_ge (L p.1 p.2) n with hlt | hge
  · exact absurd (reach_L p.2 p.1 hle) (hmin _ hlt)
  · omega

/-- I w drugą stronę — most jest równoważnością, nie tylko implikacją. -/
theorem shortest_of_L_eq (p : Node) (n : Nat) (hle : p.1 ≤ p.2) (h : L p.1 p.2 = n) :
    IsShortest p n := by
  subst h
  refine ⟨reach_L p.2 p.1 hle, ?_⟩
  intro m hm hr
  have := L_le_of_reach m p hr
  omega

theorem bridge_L (p : Node) (n : Nat) (hle : p.1 ≤ p.2) :
    IsShortest p n ↔ L p.1 p.2 = n :=
  ⟨L_eq_of_shortest p n, shortest_of_L_eq p n hle⟩

/-! ## 5.  S4 WYPROWADZONE Z `ALemat.A_lemat`

⚠️ To NIE zamyka S4 — `A_lemat` stoi na `core_le_dual` (S1), które ma `sorry`.
Zamyka natomiast pytanie „czy S4 jest luką OSOBNĄ": nie jest. -/


end A252864.MostL

end

section
-- module _DYN_Kolumny
/-
  A252864 — `_DYN_Kolumny.lean`.  CZTERY KRÓTKIE INDUKCJE Z `MOST.md:63-109`.
  Lean 4.34.0-rc2, BEZ Mathlib.

  CO TU JEST (przepisane z prozy, nie wymyślone od nowa):
    · [W11.1] `MOST.md:41`  — `ℓ(0,b)=b`, `ℓ(a,0)=a+1`          → `row_zero`, `col_b0`
    · [M2.1]  `MOST.md:65`  — LEMAT KOLUMNOWY `ℓ(a,b)=h(a)+(b−a)` dla `b ≥ a`  → `L_col`
    · [M2.2]  `MOST.md:70`  — JEDEN WĘZEŁ NA KOLUMNĘ dla `n ≥ próg(a)`         → `col_one`
    · [M3]    `MOST.md:80`  — WIERSZ `b=0`                                     → `row_unique`
    · [M5.1]  `MOST.md:100` — `ℓ(c,d) = c + κ(d)`                              → `kappa_row`

  ⚠️ UKŁAD WSPÓŁRZĘDNYCH.  `MOST.md` pisze `(a,b)` z `A:(a,b)→(a,b+1)`,
  `B:(a,b)→(a+b,a)`.  Lean (`ALemat.L j k`) używa `(j,k)` z `k = a+b`.
  Słownik:  `ℓ(a,b) = L a (a+b)`.  Zatem:
    `h(a) := ℓ(a,a) = L a (2a)`   ·   `ℓ(a,0) = L a a`   ·   `ℓ(c,d) = L c (c+d)`.

  ⛔ ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.  Wartości skończone `L`
  liczone przez `simp [L]` (równania definicyjne) — kontrola ujemna: `L 8 8 = 99`
  NIE przechodzi przez `simp [L]` (zmierzone, `_DYN_probe2.lean`).
-/

namespace A252864.DYN

open A252864.ALemat

/-! ## 0.  Tablica [M1] — `h`, `M`, `próg` jako funkcje, nie jako komentarz -/

/-- `h(a) = ℓ(a,a)`, tabela `MOST.md:50-59` (kolumna `h(a)`). -/
def hval : Nat → Nat
  | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 8 | _ => 9



theorem hval_eq (a : Nat) (ha : a ≤ 7) : L a (2 * a) = hval a := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hval, L]

/-! ## 1.  [W11.1] — dwa brzegi, wprost z definicji `L` -/

/-- `MOST.md:41` — `ℓ(0,b) = b`. -/
theorem row_zero (k : Nat) : L 0 k = k := by rw [L]

/-- `MOST.md:41` — `ℓ(a,0) = a+1` dla `a ≥ 1`. -/
theorem col_b0 (a : Nat) (ha : 1 ≤ a) : L a a = a + 1 := by
  cases a with
  | zero => omega
  | succ j => rw [L]; simp

/-! ## 2.  [M2.1] LEMAT KOLUMNOWY — `MOST.md:65-67`

> Dla `b ≥ a` węzeł `(a,b+1)` nie ma B-rodzica, więc `ℓ(a,b+1) = ℓ(a,b)+1`;
> indukcja od `b = a`.

W `(j,k)`: „`b ≥ a`" to „`k ≥ 2a`", a „brak B-rodzica" to dokładnie przesłanka
`2*(j+1) < k` lematu `L_step_no_B` (`ALematDef.lean:205`). -/

theorem L_col (a : Nat) : ∀ d : Nat, L a (2 * a + d) = L a (2 * a) + d := by
  intro d
  induction d with
  | zero => simp
  | succ e ih =>
    cases a with
    | zero => simp [row_zero]
    | succ j =>
      have hlt : 2 * (j + 1) < 2 * (j + 1) + (e + 1) := by omega
      have hs := L_step_no_B j (2 * (j + 1) + (e + 1)) hlt
      have he : 2 * (j + 1) + (e + 1) - 1 = 2 * (j + 1) + e := by omega
      rw [he] at hs
      rw [hs, ih]
      omega

/-- Postać z `MOST.md:65` po podstawieniu `h`: `ℓ(a,b) = h(a) + (b−a)` dla `b ≥ a`, `a ≤ 7`. -/
theorem L_col_h (a k : Nat) (ha : a ≤ 7) (hk : 2 * a ≤ k) :
    L a k = hval a + (k - 2 * a) := by
  have e : k = 2 * a + (k - 2 * a) := by omega
  rw [e, L_col a (k - 2 * a), hval_eq a ha]
  omega

/-! ## 3.  [M3] WIERSZ `b = 0` — `MOST.md:80-82` -/



/-! ## 4.  [M2.2] JEDEN WĘZEŁ NA KOLUMNĘ — `MOST.md:70-76`

> Dla `b ≥ a` funkcja `b ↦ ℓ(a,b)` jest ściśle rosnąca i przebiega `{h(a), h(a)+1, …}`.
> Dla `b < a` (skończenie wiele) wszystkie `ℓ(a,b) ≤ M(a) < n`.

Druga połowa to 28 wartości skończonych — wypisane, nie założone. -/




/-! ## 5.  [M5.1] WZORY WIERSZOWE `ℓ(c,d) = c + κ(d)` — `MOST.md:100-107`

`κ = 1, 2, 1, 0, −1, −2, −3, −4` dla `d = 0..7` — WARTOŚCI UJEMNE.  Żeby nie
wychodzić z `Nat`, zapisuję `κ(d) + 4` (czyli `5,6,5,4,3,2,1,0`) i twierdzenie
w postaci `L c (c+d) + 4 = c + kap d`. -/

/-- `κ(d) + 4`. -/
def kap : Nat → Nat
  | 0 => 5 | 1 => 6 | 2 => 5 | 3 => 4 | 4 => 3 | 5 => 2 | 6 => 1 | _ => 0

/-- Rozwinięcie [B1] w wierszu: `ℓ(c,d) = 1 + min(ℓ(c,d−1), ℓ(d,c−d))`. -/
theorem row_step (c d : Nat) (hd : 1 ≤ d) (hc : 2 * d ≤ c) :
    L c (c + d) = 1 + min (L c (c + d - 1)) (L d c) := by
  have hc1 : 1 ≤ c := by omega
  have hcc : c - 1 + 1 = c := by omega
  have hs := L_step_two (c - 1) (c + d) (by omega) (by omega)
  rw [hcc] at hs
  have he : c + d - c = d := by omega
  rw [he] at hs
  exact hs

/-- **[M5.1]** Dla `d ≤ 7` i `c ≥ max(1, 2d)`: `ℓ(c,d) = c + κ(d)`.
    Indukcja po `d`, dokładnie jak `MOST.md:102-105`. -/
theorem kappa_row : ∀ (d : Nat), d ≤ 7 → ∀ (c : Nat), 1 ≤ c → 2 * d ≤ c →
    L c (c + d) + 4 = c + kap d := by
  intro d
  induction d with
  | zero =>
    intro _ c hc _
    have : c + 0 = c := by omega
    rw [this, col_b0 c hc]
    simp [kap]
  | succ e ih =>
    intro hd7 c hc hcd
    have hstep := row_step c (e + 1) (by omega) hcd
    -- pierwszy człon: hipoteza indukcyjna dla `e`
    have h1 : L c (c + e) + 4 = c + kap e := ih (by omega) c hc (by omega)
    have hcm : c + (e + 1) - 1 = c + e := by omega
    rw [hcm] at hstep
    -- drugi człon: lemat kolumnowy [M2.1] w kolumnie `e+1`
    have h2 : L (e + 1) c = hval (e + 1) + (c - 2 * (e + 1)) :=
      L_col_h (e + 1) c (by omega) hcd
    rw [hstep]
    -- rozstrzygnięcie minimum: oba człony to `c + stała`, więc `omega` (zna `min` na ℕ)
    -- po rozbiciu `e` na 7 przypadków (wartości `hval`, `kap` są wtedy konkretne)
    have he : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 ∨ e = 4 ∨ e = 5 ∨ e = 6 := by omega
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      (simp only [kap, hval] at h1 h2 ⊢; omega)

end A252864.DYN

end

section
-- module _DYN_Drzewo
/-
  A252864 — `_DYN_Drzewo.lean`.  DRZEWO A-PREFERUJĄCE ([D9], `MOST.md:30-31`).
  Lean 4.34.0-rc2, BEZ Mathlib.

  PO CO TEN PLIK ISTNIEJE
  Dowód `thm:dynamics` (`MOST.md:400-402`) zaczyna się od zdania:
    „każdy węzeł ≠(0,0) ma DOKŁADNIE JEDNEGO rodzica-drzewowego i leży on
     na poziomie n−1"
  i całe [R3] jest rozbiorem względem tego rodzica.  **W repo Leanowym pojęcia
  drzewa A-preferującego NIE MA NIGDZIE** (grep 24.08: `Sequence`, `Bfs`, `Tree`,
  `ALemat*`, `MostL` — zero trafień; jedyne „B-rodzic" to człon rekurencji Bellmana,
  nie wybór rodzica).  `Seq.parentInR` liczy KANDYDATÓW na rodzica, a nie rodzica
  drzewowego — i sam `Sequence.lean:970-978` odnotowuje, że obie definicje DAJĄ
  RÓŻNE LICZBY (`inflow 9 = 6` wobec 7 po rodzicu rzeczywistym).

  Ten plik dokłada brakującą cegłę, BEZ A-LEMATU:
    · `tparent`      — rodzic-drzewowy, definicja obliczalna
    · `tparent_lvl`  — leży DOKŁADNIE poziom niżej           (`MOST.md:401-402`)
    · `tparent_le`   — zostaje w dziedzinie `j ≤ k`
    · `tparent_is_A_or_B` — jest A-rodzicem albo B-rodzicem, trzeciej opcji nie ma
    · `tchild_iff_A` — A-dziecko jest dzieckiem drzewowym ⟺ `ℓ(A p) = ℓ(p)+1`
                       (to jest DOKŁADNIE część „A-dziecko" dowodu `thm:children`,
                        `MOST.md:366-369` — bez A-LEMATU, bo A-LEMAT wchodzi
                        dopiero przy PRZEŁOŻENIU tego warunku na klasy `I₃∪I₄∪I₅`)

  ⛔ ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.
-/

namespace A252864.DYN

open A252864.ALemat

/-! ## 1.  Rodzic-drzewowy

`MOST.md:30-31` ([D9]): rodzicem `p=(a,b) ≠ (0,0)` jest A-rodzic `(a,b−1)`,
gdy `b ≥ 1` i `ℓ(a,b−1) = ℓ(p)−1`; w przeciwnym razie B-rodzic `(b, a−b)`.

W `(j,k)`: A-rodzic `(j,k)` to `(j, k−1)` (istnieje ⟺ `j < k`),
B-rodzic to `(k−j, j)` (istnieje ⟺ `k ≤ 2j`). -/

def tparent (j k : Nat) : Nat × Nat :=
  if j < k ∧ L j (k - 1) + 1 = L j k then (j, k - 1) else (k - j, j)

/-- Rodzic-drzewowy jest A-rodzicem albo B-rodzicem — trzeciej możliwości nie ma. -/
theorem tparent_is_A_or_B (j k : Nat) :
    tparent j k = (j, k - 1) ∨ tparent j k = (k - j, j) := by
  unfold tparent
  by_cases h : j < k ∧ L j (k - 1) + 1 = L j k
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

/-- **`MOST.md:401-402`** — rodzic-drzewowy leży DOKŁADNIE poziom niżej.
    Bez A-LEMATU: cała treść siedzi w rekurencji dwóch rodziców [B1]. -/
theorem tparent_lvl (j k : Nat) (hjk : j ≤ k) (hne : ¬ (j = 0 ∧ k = 0)) :
    L (tparent j k).1 (tparent j k).2 + 1 = L j k := by
  unfold tparent
  by_cases hA : j < k ∧ L j (k - 1) + 1 = L j k
  · simp only [hA, if_pos]
    exact hA.2
  · -- A-rodzic NIE jest geodezyjny ⇒ musi nim być B-rodzic
    simp only [hA, if_neg, not_false_iff]
    cases j with
    | zero =>
      -- `L 0 k = k`, a `L 0 (k−1) + 1 = k` dla `k ≥ 1` — więc gałąź A zawsze łapie;
      -- pozostaje wyłącznie `k = 0`, wykluczone przez `hne`.
      exfalso
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact hne ⟨rfl, rfl⟩
      · exact hA ⟨hk, by rw [row_zero, row_zero]; omega⟩
    | succ i =>
      by_cases h1 : k ≤ i + 1
      · -- `k = i+1` (bo `i+1 ≤ k`): B-rodzic to `(0, i+1)`, poziom `i+1`
        have hk : k = i + 1 := Nat.le_antisymm h1 hjk
        subst hk
        have e0 : i + 1 - (i + 1) = 0 := by omega
        rw [e0, row_zero, L]
        simp
      · by_cases h2 : k ≤ 2 * (i + 1)
        · have hs := L_step_two i k (by omega) h2
          -- minimum musi być osiągnięte na B-rodzicu, bo A-rodzic odpadł
          have hmin := Nat.min_le_left (L (i + 1) (k - 1)) (L (k - (i + 1)) (i + 1))
          have hmin2 := Nat.min_le_right (L (i + 1) (k - 1)) (L (k - (i + 1)) (i + 1))
          have hnotA : L (i + 1) (k - 1) + 1 ≠ L (i + 1) k := by
            intro hc; exact hA ⟨by omega, hc⟩
          omega
        · -- brak B-rodzica ⇒ gałąź A jest wymuszona ⇒ `hA` nie mogło zawieść
          exfalso
          have hs := L_step_no_B i k (by omega)
          exact hA ⟨by omega, by omega⟩

/-- Rodzic-drzewowy zostaje w dziedzinie drzewa (`j ≤ k`). -/
theorem tparent_le (j k : Nat) (hjk : j ≤ k) (hne : ¬ (j = 0 ∧ k = 0)) :
    (tparent j k).1 ≤ (tparent j k).2 := by
  by_cases hA : j < k ∧ L j (k - 1) + 1 = L j k
  · simp only [tparent, if_pos hA]
    -- A-rodzic `(j, k−1)`: trzeba `j ≤ k−1`, czyli `j < k` — to jest `hA.1`
    show j ≤ k - 1
    have := hA.1
    omega
  · simp only [tparent, if_neg hA]
    -- B-rodzic `(k−j, j)`: trzeba `k − j ≤ j`, czyli `k ≤ 2j`.
    -- Gdy `k > 2j`, B-rodzica nie ma — ale wtedy gałąź A jest wymuszona (`L_step_no_B`),
    -- więc `hA` nie mogło zawieść.
    show k - j ≤ j
    rcases Nat.lt_or_ge (2 * j) k with hk2 | hk2
    · exfalso
      cases j with
      | zero =>
        exact hA ⟨by omega, by rw [row_zero, row_zero]; omega⟩
      | succ i =>
        have hs := L_step_no_B i k (by omega)
        exact hA ⟨by omega, by omega⟩
    · omega

/-! ## 2.  Część „A-dziecko" dowodu `thm:children` (`MOST.md:366-369`)

> `A(p)=(a,b+1)` jest dzieckiem drzewowym `p` ⟺ `ℓ(a,b+1)=ℓ(a,b)+1`.

To jest połowa `thm:children`, która **NIE stoi na A-LEMACIE** — A-LEMAT wchodzi
dopiero w następnym zdaniu, przy przełożeniu warunku `ℓ(a,b+1)=ℓ(a,b)+1` na
przynależność `p ∈ I₃∪I₄∪I₅`. -/

/-- Węzeł `q` jest dzieckiem drzewowym `p`, gdy `p` jest jego rodzicem-drzewowym. -/
def IsTChild (p q : Nat × Nat) : Prop := tparent q.1 q.2 = p

/-- **`MOST.md:366-369`, kierunki (⟸) i (⟹) razem.**
    A-dziecko `(j,k+1)` jest dzieckiem drzewowym `(j,k)` ⟺ `ℓ` rośnie o 1. -/
theorem tchild_iff_A (j k : Nat) (hjk : j ≤ k) :
    IsTChild (j, k) (j, k + 1) ↔ L j (k + 1) = L j k + 1 := by
  have hk1 : k + 1 - 1 = k := by omega
  simp only [IsTChild, tparent, hk1]
  constructor
  · intro h
    by_cases hA : j < k + 1 ∧ L j k + 1 = L j (k + 1)
    · omega
    · -- gałąź „else": rodzicem byłby B-rodzic `(k+1−j, j)`; ale wtedy `(k+1−j, j) = (j,k)`
      -- wymusza `j = k` i `k + 1 − j = j`, czyli `k + 1 = 2j = 2k` ⇒ `k = 1`, `j = 1`.
      -- Sprawdzenie wprost: `L 1 2 = 3`, `L 1 1 = 2` — więc gałąź A JEDNAK działa.
      rw [if_neg hA] at h
      have h1 : k + 1 - j = j := congrArg Prod.fst h
      have h2 : j = k := congrArg Prod.snd h
      subst h2
      have hj : j = 1 := by omega
      subst hj
      exact absurd ⟨by omega, by simp [L]⟩ hA
  · intro h
    rw [if_pos ⟨by omega, by omega⟩]

end A252864.DYN

end

section
-- module _DYN2_R2
/-
  A252864 — `_DYN2_R2.lean`.  TWIERDZENIE `[R2]` (`MOST.md:360-376`) W CAŁOŚCI.
  Lean 4.34.0-rc2, BEZ Mathlib.

  ⛔ ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.

  CO TU JEST
  · `KW.*`      — rozwijanie kwadratów (rdzeń Lean nie ma `ring`; `omega` jest liniowa)
  · `conj_id`   — TOŻSAMOŚĆ SPRZĘŻENIA [D7.2].  `MOST.md:374` nazywa to „rachunkiem
                  sprzężeń w Z[√5]"; w liczbach całkowitych to JEDNA równość:
                     (3a+b+1)² + (a+2b+2)² = 5(a+b+1)² + 5a²
  · `R2_A`      — A-dziecko jest dzieckiem drzewowym ⟺ `(a+2b+3)² > 5(a+1)²`
                  (czyli ⟺ `p ∈ I₃∪I₄∪I₅`).  Stoi na `ALemat.A_lemat` — ZAMKNIĘTYM.
  · `R2_B`      — B-dziecko jest dzieckiem drzewowym ⟺ `(a+2b+2)² ≥ 5a²`
                  (czyli ⟺ `p ∉ I₁`).  Stoi na `A_lemat` W WĘŹLE `y=(a+b,a−1)` + `conj_id`.
  · `mem_gen_iff` — most BFS → arytmetyka: `p ∈ (run n).2.1 ↔ p.1 ≤ p.2 ∧ L p.1 p.2 = n`
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-! ## 0.  Kwadraty ręcznie — `ring` nie istnieje bez Mathlib -/
namespace KW

theorem sq3 (p q r : Nat) : (p + q + r) * (p + q + r)
    = p*p + q*q + r*r + 2*(p*q) + 2*(p*r) + 2*(q*r) := by
  have h1 : q * p = p * q := Nat.mul_comm q p
  have h2 : r * p = p * r := Nat.mul_comm r p
  have h3 : r * q = q * r := Nat.mul_comm r q
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem c33 (a : Nat) : (3*a)*(3*a) = 9*(a*a) := by
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
theorem c3b (a b : Nat) : (3*a)*b = 3*(a*b) := by
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
theorem ca2b (a b : Nat) : a*(2*b) = 2*(a*b) := by
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
theorem c2b2b (b : Nat) : (2*b)*(2*b) = 4*(b*b) := by
  simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- `x^2 = x*x` — rdzeń nie ma `sq`. -/
theorem sqp (x : Nat) : x^2 = x*x := by
  simp [Nat.pow_succ]

end KW

open KW

/-! ## 1.  TOŻSAMOŚĆ SPRZĘŻENIA [D7.2] -/

/-- **[D7.2] w liczbach całkowitych.**  `MOST.md:374` mówi „rachunek sprzężeń";
    to jest ten rachunek, wykonany.  Węzeł `p=(a,b)`, węzeł `y=(a+b, a−1)`:
    `u := a+2b+2` (próg `I₁` dla `p`), `w := 3a+b+1` (próg `I₂` dla `y`). -/
theorem conj_id (a b : Nat) :
    (3*a+b+1)*(3*a+b+1) + (a+2*b+2)*(a+2*b+2)
      = 5*((a+b+1)*(a+b+1)) + 5*(a*a) := by
  rw [sq3 (3*a) b 1, sq3 a (2*b) 2, sq3 a b 1]
  rw [c33 a, c3b a b, ca2b a b, c2b2b b]
  omega

/-- Wniosek: `p ∈ I₁ ⟺ y ∉ I₁∪I₂`.  Dokładnie zdanie `MOST.md:375`. -/
theorem conj_iff (a b : Nat) :
    ((a+2*b+2)*(a+2*b+2) < 5*(a*a)) ↔ (5*((a+b+1)*(a+b+1)) < (3*a+b+1)*(3*a+b+1)) := by
  have h := conj_id a b
  omega

/-! ## 2.  Most BFS → arytmetyka -/

/-- `p` leży w pokoleniu `n` ⟺ `L p.1 p.2 = n` (i `p` jest w dziedzinie drzewa). -/
theorem mem_gen_iff (p : Node) (n : Nat) :
    p ∈ (run n).2.1 ↔ (p.1 ≤ p.2 ∧ L p.1 p.2 = n) := by
  constructor
  · intro h
    have hle : p.1 ≤ p.2 := Bfs.gen_le n p h
    exact ⟨hle, (bridge_L p n hle).mp ((gen_eq_dist p n).mp h)⟩
  · rintro ⟨hle, hL⟩
    exact (gen_eq_dist p n).mpr ((bridge_L p n hle).mpr hL)

/-! ## 3.  `[R2]` — A-CZĘŚĆ (`MOST.md:366-371`) -/

/-- **[R2], A-dziecko.**  Dla `a ≥ 8`, `b ≥ 1`: A-dziecko węzła `(a, a+b)` jest jego
    dzieckiem DRZEWOWYM ⟺ `(a+2b+3)² > 5(a+1)²`, czyli ⟺ węzeł leży w `I₃∪I₄∪I₅`. -/
theorem R2_A (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) :
    IsTChild (a, a + b) (a, a + b + 1) ↔ (a + 2*b + 3)^2 > 5*(a+1)^2 :=
  (tchild_iff_A a (a + b) (by omega)).trans (A_lemat a b ha hb)

/-! ## 4.  `[R2]` — B-CZĘŚĆ (`MOST.md:372-376`) -/


/-- Rodzic-drzewowy węzła `(a+b, 2a+b)` przy `a ≥ 8` — rozstrzygnięcie gałęzi `if`. -/
theorem tparent_B_node (a b : Nat) (ha : 8 ≤ a) :
    IsTChild (a, a + b) (a + b, 2*a + b)
      ↔ ¬ (L (a+b) (2*a + b - 1) + 1 = L (a+b) (2*a + b)) := by
  have hk : 2*a + b - 1 = 2*a + b - 1 := rfl
  simp only [IsTChild, tparent]
  by_cases hA : a + b < 2*a + b ∧ L (a+b) (2*a + b - 1) + 1 = L (a+b) (2*a + b)
  · rw [if_pos hA]
    constructor
    · intro h
      -- `(a+b, 2a+b−1) = (a, a+b)` wymusza `b = 0` i `a = 1` — sprzeczne z `a ≥ 8`
      exfalso
      have h1 : a + b = a := congrArg Prod.fst h
      have h2 : 2*a + b - 1 = a + b := congrArg Prod.snd h
      omega
    · intro h; exact absurd hA.2 h
  · have hlt : a + b < 2*a + b := by omega
    rw [if_neg hA]
    constructor
    · intro _ hc; exact hA ⟨hlt, hc⟩
    · intro _
      have e : 2*a + b - (a + b) = a := by omega
      rw [e]

/-- **[R2], B-dziecko.**  Dla `a ≥ 8`, `b ≥ 0`: B-dziecko węzła `(a, a+b)` jest jego
    dzieckiem DRZEWOWYM ⟺ `(a+2b+2)² ≥ 5a²`, czyli ⟺ węzeł NIE leży w `I₁`.
    Dowód: A-LEMAT w węźle `y = (a+b, a−1)` + `conj_id`. -/
theorem R2_B (a b : Nat) (ha : 8 ≤ a) :
    IsTChild (a, a + b) (a + b, 2*a + b) ↔ ¬ ((a+2*b+2)*(a+2*b+2) < 5*(a*a)) := by
  rw [tparent_B_node a b ha]
  -- A-LEMAT w `y = (a+b, a−1)`
  have hy := A_lemat (a + b) (a - 1) (by omega) (by omega)
  have e1 : a + b + (a - 1) + 1 = 2*a + b := by omega
  have e2 : a + b + (a - 1) = 2*a + b - 1 := by omega
  have e3 : (a + b) + 2*(a - 1) + 3 = 3*a + b + 1 := by omega
  rw [e1, e2, e3] at hy
  rw [sqp, sqp] at hy
  have hc := conj_iff a b
  constructor
  · intro h hI1
    exact h ((hy.mpr (by omega)).symm)
  · intro h hstep
    have := hy.mp hstep.symm
    omega

end A252864.DYN2
end

section
-- module _DYN2_Spine
/-
  A252864 — `_DYN2_Spine.lean`.  KRĘGOSŁUP ROZBIORU `[R3]` (`MOST.md:400-416`).
  ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.

  Dowód `thm:dynamics` jest rozbiorem zbioru `R ∩ poziom n` względem RODZICA-DRZEWOWEGO.
  Ten plik dostarcza sam rozbiór — bez klas, bez zliczania:
    · `mem_R_gen_iff`  — członkostwo w `R ∩ poziom n` w czystej arytmetyce `L`
    · `tparent_cases`  — rodzic to A-rodzic `(a,b−1)` albo B-rodzic `(b,a−b)`, trzeciej opcji nie ma
    · `parent_A_iff`   — który z nich, wyrażone NIERÓWNOŚCIĄ (przez `R2_A`, czyli przez A-LEMAT)
    · `b1_class0`      — cały wiersz `b = 1` leży w `I₁` (to jest głowa napływu `W(n)`)
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-! ## 1.  `R ∩ poziom n` w arytmetyce -/





/-! ## 2.  Dwa możliwe rodzice — i rozstrzygnięcie, który to jest -/

/-- `MOST.md:400-402` — rodzic-drzewowy węzła `(a,b) ∈ R` to A-rodzic `(a,b−1)`
    albo B-rodzic `(b, a−b)`; w zapisie `(j,k)`: `(a, a+b−1)` albo `(b, a)`. -/
theorem tparent_cases (a b : Nat) :
    tparent a (a + b) = (a, a + b - 1) ∨ tparent a (a + b) = (b, a) := by
  have h := tparent_is_A_or_B a (a + b)
  have e : a + b - a = b := by omega
  rw [e] at h
  exact h

/-- **Który rodzic** — przez `R2_A` w węźle `(a, b−1)`, czyli przez A-LEMAT.
    A-rodzic jest rodzicem-drzewowym ⟺ `(a+2b+1)² > 5(a+1)²`. -/
theorem parent_A_iff (a bq : Nat) (ha : 8 ≤ a) (hbq : 1 ≤ bq) :
    tparent a (a + bq + 1) = (a, a + bq) ↔ (a + 2*bq + 3)^2 > 5*(a+1)^2 := by
  have h := R2_A a bq ha hbq
  simpa [IsTChild] using h

/-! ## 3.  Wiersz `b = 1` — głowa napływu.  `MOST.md:388`, węzeł `(n−2, 1)`.

Dla `a ≥ 8` węzeł `(a,1)` leży w `I₁`: `(a+4)² < 5a² ⟺ 4a² > 8a+16 ⟺ a² > 2a+4`. -/

theorem b1_in_I1 (a : Nat) (ha : 8 ≤ a) : (a + 2*1 + 2) * (a + 2*1 + 2) < 5 * (a * a) := by
  -- `(a+4)² < 5a²`.  Podstawienie `a = q + 8` linearyzuje po rozwinięciu kwadratów.
  obtain ⟨q, rfl⟩ : ∃ q, a = q + 8 := ⟨a - 8, by omega⟩
  have e1 : (q + 8 + 2*1 + 2) * (q + 8 + 2*1 + 2) = q*q + 24*q + 144 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have e2 : 5 * ((q + 8) * (q + 8)) = 5*(q*q) + 80*q + 320 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [e1, e2]
  have : 0 ≤ q * q := Nat.zero_le _
  omega


end A252864.DYN2

end

section
-- module _DYN2_Ksztalt
/-
  A252864 — `_DYN2_Ksztalt.lean`.  KSZTAŁT TEZY `dynamics` — rozpisanie `foldl`/`M`/`w`
  na pięć jawnych równań.  Definicje `klR`, `MM`, `ww`, `vv` są KOPIAMI 1:1 z
  `Sequence.lean` (`klasaR1` :780-787, `M` :682-690, `w` :697-699, `v` :678-679),
  żeby dało się podstawić przez `rfl`.
  ZERO `native_decide`, ZERO `sorry`.
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat

/-- Kopia `Seq.klasaR1`. -/
def klR (p : Node) : Fin 5 :=
  let a := p.1
  let x := a + 2 * (p.2 - p.1)
  if (x + 2) * (x + 2) < 5 * (a * a) then 0
  else if (x + 3) * (x + 3) < 5 * ((a+1) * (a+1)) then 1
  else if (x + 1) * (x + 1) < 5 * ((a+1) * (a+1)) then 2
  else if x * x + 1 < 5 * ((a+1) * (a+1)) + 2 * x then 3
  else 4

/-- Kopia `Seq.M`. -/
def MM : Fin 5 → Fin 5 → Nat
  | 0, 4 => 1
  | 1, 3 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | 3, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 1
  | _, _ => 0

/-- Kopia `Seq.w`. -/
def ww : Fin 5 → Nat
  | 0 => 7
  | _ => 0

/-- Kopia `Seq.v` z jawnym parametrem klasyfikatora. -/
def vv (kl : Node → Fin 5) (n : Nat) (j : Fin 5) : Nat :=
  ((run n).2.1.filter (fun p => 8 ≤ p.1 && p.1 < p.2 && kl p == j)).length

/-! ## Rozpisanie prawej strony `dynamics` na pięć jawnych równań -/

theorem rhs_0 (kl : Node → Fin 5) (m : Nat) :
    (List.finRange 5).foldl (fun acc k => acc + MM 0 k * vv kl m k) 0 + ww 0
      = vv kl m 4 + 7 := by
  simp [List.finRange, MM, ww]

theorem rhs_1 (kl : Node → Fin 5) (m : Nat) :
    (List.finRange 5).foldl (fun acc k => acc + MM 1 k * vv kl m k) 0 + ww 1
      = vv kl m 3 := by
  simp [List.finRange, MM, ww]

theorem rhs_2 (kl : Node → Fin 5) (m : Nat) :
    (List.finRange 5).foldl (fun acc k => acc + MM 2 k * vv kl m k) 0 + ww 2
      = vv kl m 1 + vv kl m 2 := by
  simp [List.finRange, MM, ww]

theorem rhs_3 (kl : Node → Fin 5) (m : Nat) :
    (List.finRange 5).foldl (fun acc k => acc + MM 3 k * vv kl m k) 0 + ww 3
      = vv kl m 2 := by
  simp [List.finRange, MM, ww]

theorem rhs_4 (kl : Node → Fin 5) (m : Nat) :
    (List.finRange 5).foldl (fun acc k => acc + MM 4 k * vv kl m k) 0 + ww 4
      = vv kl m 3 + vv kl m 4 := by
  simp [List.finRange, MM, ww]

end A252864.DYN2

end

section
-- module _DYN2_Licz
/-
  _DYN2_Licz.lean — CZYSTO OGÓLNA maszyneria na listach pod `Seq.dynamics`.
  Lean 4.34.0-rc2, BEZ Mathlib, BEZ `sorry`/`native_decide`/`axiom`.

  Zero wiedzy o A252864.  Wszystko jest o listach: Nodup, map, append, filter, length.

  ŹRÓDŁO KLUCZOWE (rdzeń JUŻ TO MA — `best code = no code`):
    List.perm_ext_iff_of_nodup : l₁.Nodup → l₂.Nodup → (l₁.Perm l₂ ↔ ∀ a, a ∈ l₁ ↔ a ∈ l₂)
    List.Perm.length_eq        : l₁.Perm l₂ → l₁.length = l₂.length
  Z tych dwóch (L1) wynika CAŁA reszta.
-/


namespace A252864.LICZ

/-! ## (L1) Dwie listy bez powtórzeń o tej samej zawartości mają tę samą długość. -/


/-- Wersja bez `DecidableEq` — rdzeń jej nie potrzebuje, więc i my nie. -/
theorem length_eq_of_nodup_mem_iff' {α : Type _}
    (l₁ l₂ : List α) (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (h : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    l₁.length = l₂.length :=
  ((List.perm_ext_iff_of_nodup h₁ h₂).mpr h).length_eq

/-! ## (L2) Obraz injekcji zachowuje brak powtórzeń. -/

/-- **L2.**  Rdzeń NIE ma `List.Nodup.map` (sprawdzone `#check`); ma `List.pairwise_map`
    i `List.Pairwise.imp`, a `List.Nodup l` to definicyjnie `List.Pairwise (· ≠ ·) l`. -/
theorem nodup_map_of_inj {α β : Type _} (f : α → β)
    (hf : ∀ x y, f x = f y → x = y) (l : List α) (h : l.Nodup) : (l.map f).Nodup :=
  List.pairwise_map.mpr (h.imp (fun {a b} hab hfab => hab (hf a b hfab)))

/-- **L2′.**  Wersja z injektywnością TYLKO na elementach listy — słabsze założenie,
    więc mocniejsze twierdzenie.  Potrzebne, gdy `f` jest injektywne dopiero na
    węzłach osiągalnych, a nie na całym typie. -/
theorem nodup_map_mem_of_inj {α β : Type _} (f : α → β) :
    ∀ (l : List α), (∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | a :: t, hf, h => by
      have hc := List.nodup_cons.mp h
      have hrec : (t.map f).Nodup :=
        nodup_map_mem_of_inj f t
          (fun x y hx hy hfxy => hf x y (by simp [hx]) (by simp [hy]) hfxy) hc.2
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, hrec⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      have hab : a = b := hf a b (by simp) (by simp [hb]) hfb.symm
      exact hc.1 (by rw [hab]; exact hb)

/-! ## (L3) Sklejenie dwóch list rozłącznych. -/

/-- **L3.**  Rdzeń ma `List.nodup_append` (postać `↔`); to jest jej strona `mpr`
    w wygodnym dla mnie kształcie `∀ x, x ∈ l₁ → x ∈ l₂ → False`. -/
theorem nodup_append_of_disjoint {α : Type _} (l₁ l₂ : List α)
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hd : ∀ x, x ∈ l₁ → x ∈ l₂ → False) : (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h₁, h₂, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩

/-- **L3.**  Alias na `List.length_append` (rdzeń ma to z niejawnymi argumentami). -/
theorem length_append {α : Type _} (l₁ l₂ : List α) :
    (l₁ ++ l₂).length = l₁.length + l₂.length := List.length_append

/-! ## (L5) Pomocniki na filtry. -/

/-- **L5.**  Rdzeń NIE ma `List.Nodup.filter`; ma `List.Pairwise.filter` i `List.filter_sublist`. -/
theorem nodup_filter {α : Type _} (p : α → Bool) (l : List α) (h : l.Nodup) : (l.filter p).Nodup :=
  List.Nodup.sublist List.filter_sublist h

/-- **L5.**  Alias na `List.mem_filter` (rdzeń ma to z niejawnymi argumentami). -/
theorem mem_filter_iff {α : Type _} (p : α → Bool) (l : List α) (x : α) :
    x ∈ l.filter p ↔ x ∈ l ∧ p x = true := List.mem_filter


/-- Alias na `List.length_map`. -/
theorem length_map {α β : Type _} (f : α → β) (l : List α) :
    (l.map f).length = l.length := List.length_map f


/-! ## (L4) NARZĘDZIE GŁÓWNE — rozbiór listy docelowej na dwa obrazy + napływ.

  Rdzeń całej sekcji: `length_split3_mem'`.  Wszystkie pozostałe warianty
  (`'`, bez `'`, `2`, `1`) są JEGO wnioskami — jedno miejsce do sprawdzenia.

  ⚠️ Uwaga do wersji BEZ primu: założenie `hfg : ∀ x y, f x ≠ g y` jest GLOBALNE,
  a wtedy `hs` (rozłączność `s₁`,`s₂`) jest ZBĘDNE — trzymam je tylko dlatego,
  że taka jest zamówiona sygnatura.  Przy `f = g` `hfg` jest FAŁSZYWE
  (dałoby `f x ≠ f x`), więc dla „ta sama funkcja, dwie rozłączne listy"
  używaj wersji z primem (`hdisj` ograniczone do elementów list). -/

/-- **L4 — rdzeń.**  `dst` bez powtórzeń = obraz `s₁` przez `f` ⊍ obraz `s₂` przez `g` ⊍ `extra`.
    Injektywność wymagana TYLKO na elementach odpowiednich list. -/
theorem length_split3_mem' {α β : Type _}
    (dst : List β) (s₁ s₂ : List α) (extra : List β) (f g : α → β)
    (hdst : dst.Nodup) (h₁ : s₁.Nodup) (h₂ : s₂.Nodup) (hex : extra.Nodup)
    (hf : ∀ x y, x ∈ s₁ → y ∈ s₁ → f x = f y → x = y)
    (hg : ∀ x y, x ∈ s₂ → y ∈ s₂ → g x = g y → x = y)
    (hdisj : ∀ x y, x ∈ s₁ → y ∈ s₂ → f x ≠ g y)
    (hex_f : ∀ x z, x ∈ s₁ → z ∈ extra → f x ≠ z)
    (hex_g : ∀ x z, x ∈ s₂ → z ∈ extra → g x ≠ z)
    (hmem : ∀ z, z ∈ dst ↔ ((∃ x, x ∈ s₁ ∧ f x = z) ∨ (∃ x, x ∈ s₂ ∧ g x = z) ∨ z ∈ extra)) :
    dst.length = s₁.length + s₂.length + extra.length := by
  have hn2 : ((s₂.map g) ++ extra).Nodup := by
    refine nodup_append_of_disjoint _ _ (nodup_map_mem_of_inj g s₂ hg h₂) hex ?_
    intro z hz hze
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    exact hex_g x _ hx hze rfl
  have hn : ((s₁.map f) ++ ((s₂.map g) ++ extra)).Nodup := by
    refine nodup_append_of_disjoint _ _ (nodup_map_mem_of_inj f s₁ hf h₁) hn2 ?_
    intro z hz hzr
    rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩
    rcases List.mem_append.mp hzr with hzr | hzr
    · rcases List.mem_map.mp hzr with ⟨y, hy, hgy⟩
      exact hdisj x y hx hy hgy.symm
    · exact hex_f x _ hx hzr rfl
  have hiff : ∀ z, z ∈ dst ↔ z ∈ (s₁.map f) ++ ((s₂.map g) ++ extra) := by
    intro z
    rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map]
    exact hmem z
  rw [length_eq_of_nodup_mem_iff' dst _ hdst hn hiff, List.length_append, List.length_append,
      List.length_map, List.length_map, Nat.add_assoc]

/-- **L4′.**  Wersja z injektywnością globalną i rozłącznością OBRAZÓW (`hdisj`). -/
theorem length_split3' {α β : Type _} [DecidableEq β]
    (dst : List β) (s₁ s₂ : List α) (extra : List β) (f g : α → β)
    (hdst : dst.Nodup) (h₁ : s₁.Nodup) (h₂ : s₂.Nodup) (hex : extra.Nodup)
    (hf : ∀ x y, f x = f y → x = y) (hg : ∀ x y, g x = g y → x = y)
    (hdisj : ∀ x y, x ∈ s₁ → y ∈ s₂ → f x ≠ g y)
    (hex_f : ∀ x z, x ∈ s₁ → z ∈ extra → f x ≠ z)
    (hex_g : ∀ x z, x ∈ s₂ → z ∈ extra → g x ≠ z)
    (hmem : ∀ z, z ∈ dst ↔ ((∃ x, x ∈ s₁ ∧ f x = z) ∨ (∃ x, x ∈ s₂ ∧ g x = z) ∨ z ∈ extra)) :
    dst.length = s₁.length + s₂.length + extra.length :=
  length_split3_mem' dst s₁ s₂ extra f g hdst h₁ h₂ hex
    (fun x y _ _ h => hf x y h) (fun x y _ _ h => hg x y h)
    hdisj hex_f hex_g hmem


/-- **L4′ (dwa źródła), injektywność tylko na listach.** -/
theorem length_split2_mem' {α β : Type _}
    (dst : List β) (s₁ s₂ : List α) (f g : α → β)
    (hdst : dst.Nodup) (h₁ : s₁.Nodup) (h₂ : s₂.Nodup)
    (hf : ∀ x y, x ∈ s₁ → y ∈ s₁ → f x = f y → x = y)
    (hg : ∀ x y, x ∈ s₂ → y ∈ s₂ → g x = g y → x = y)
    (hdisj : ∀ x y, x ∈ s₁ → y ∈ s₂ → f x ≠ g y)
    (hmem : ∀ z, z ∈ dst ↔ ((∃ x, x ∈ s₁ ∧ f x = z) ∨ (∃ x, x ∈ s₂ ∧ g x = z))) :
    dst.length = s₁.length + s₂.length := by
  have h := length_split3_mem' dst s₁ s₂ [] f g hdst h₁ h₂ (by simp) hf hg hdisj
    (fun x z _ hz => by simp at hz) (fun x z _ hz => by simp at hz)
    (fun z => by rw [hmem z]; simp)
  simpa using h

/-- **L4′ (dwa źródła), injektywność globalna.**  TA WERSJA JEST WAŻNIEJSZA od `length_split2`:
    działa też, gdy `f = g` a `s₁`,`s₂` są dwiema rozłącznymi listami. -/
theorem length_split2' {α β : Type _} [DecidableEq β]
    (dst : List β) (s₁ s₂ : List α) (f g : α → β)
    (hdst : dst.Nodup) (h₁ : s₁.Nodup) (h₂ : s₂.Nodup)
    (hf : ∀ x y, f x = f y → x = y) (hg : ∀ x y, g x = g y → x = y)
    (hdisj : ∀ x y, x ∈ s₁ → y ∈ s₂ → f x ≠ g y)
    (hmem : ∀ z, z ∈ dst ↔ ((∃ x, x ∈ s₁ ∧ f x = z) ∨ (∃ x, x ∈ s₂ ∧ g x = z))) :
    dst.length = s₁.length + s₂.length :=
  length_split2_mem' dst s₁ s₂ f g hdst h₁ h₂
    (fun x y _ _ h => hf x y h) (fun x y _ _ h => hg x y h) hdisj hmem


/-- **L4 (jedno źródło).** -/
theorem length_split1 {α β : Type _} [DecidableEq β]
    (dst : List β) (s : List α) (f : α → β)
    (hdst : dst.Nodup) (hs : s.Nodup) (hf : ∀ x y, f x = f y → x = y)
    (hmem : ∀ z, z ∈ dst ↔ ∃ x, x ∈ s ∧ f x = z) :
    dst.length = s.length := by
  have hiff : ∀ z, z ∈ dst ↔ z ∈ s.map f := fun z => by rw [List.mem_map]; exact hmem z
  rw [length_eq_of_nodup_mem_iff' dst _ hdst (nodup_map_of_inj f hf s hs) hiff, List.length_map]


end A252864.LICZ

end

section
-- module _DYN2_Wiersze
/-
  A252864 — `_DYN2_Wiersze.lean`.  WIERSZE MACIERZY `M` JAKO RÓWNOŚCI DŁUGOŚCI LIST.
  ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-! ## 0.  `[D3.1]` — żaden węzeł nie leży na progu (niewymierność √5) -/

/-- `m² ≠ 5n²` dla `n ≥ 1` — niewymierność √5 w postaci, której potrzebuję ([D3.1]). -/
theorem sq5_mod (m : Nat) (h : (m * m) % 5 = 0) : m % 5 = 0 := by
  have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  have e : (m * m) % 5 = ((m % 5) * (m % 5)) % 5 := Nat.mul_mod m m 5
  rcases hm with h5|h5|h5|h5|h5 <;> rw [h5] at e <;> omega

theorem nosq5 : ∀ m n : Nat, 1 ≤ n → m * m ≠ 5 * (n * n) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m IH =>
    intro n hn hc
    have h5m : m % 5 = 0 := by
      apply sq5_mod
      omega
    obtain ⟨t, ht⟩ : ∃ t, m = 5 * t := ⟨m / 5, by omega⟩
    subst ht
    -- 25t² = 5n²  ⇒  n² = 5t²
    have e1 : 5 * t * (5 * t) = 5 * (5 * (t * t)) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [e1] at hc
    have e2 : n * n = 5 * (t * t) := by omega
    have e3 : (5*t) * (5*t) = 25 * (t * t) := by
      simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    have ht1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with rfl | h
      · exfalso
        have : n * n = 0 := by simpa using e2
        have hn0 : n = 0 := by
          rcases Nat.eq_zero_or_pos n with rfl | hp
          · rfl
          · exfalso; have := Nat.mul_le_mul hp hp; omega
        omega
      · exact h
    have hlt : n < 5 * t := by
      rcases Nat.lt_or_ge n (5 * t) with h | hge
      · exact h
      · exfalso
        have h1 : (5*t) * (5*t) ≤ n * n := Nat.mul_le_mul hge hge
        rw [e3] at h1
        have htt : 1 ≤ t * t := Nat.mul_le_mul ht1 ht1
        omega
    exact IH n hlt t ht1 e2

/-! ## 1.  Warunki klas jako nazwane predykaty -/

abbrev C0 (a b : Nat) : Prop := (a+2*b+2)*(a+2*b+2) < 5*(a*a)
abbrev C1 (a b : Nat) : Prop := (a+2*b+3)*(a+2*b+3) < 5*((a+1)*(a+1))
abbrev C2 (a b : Nat) : Prop := (a+2*b+1)*(a+2*b+1) < 5*((a+1)*(a+1))
abbrev C3 (a b : Nat) : Prop := (a+2*b)*(a+2*b) + 1 < 5*((a+1)*(a+1)) + 2*(a+2*b)

theorem klR_val (a b : Nat) : klR (a, a+b) =
    (if C0 a b then 0 else if C1 a b then 1 else if C2 a b then 2 else if C3 a b then 3 else 4) := by
  simp only [klR, Nat.add_sub_cancel_left, C0, C1, C2, C3]

theorem klR_eq2 (a b : Nat) : klR (a, a+b) = 2 ↔ (¬ C0 a b ∧ ¬ C1 a b ∧ C2 a b) := by
  rw [klR_val]; by_cases h0 : C0 a b
  · simp [h0]
  · by_cases h1 : C1 a b
    · simp [h0, h1]
    · by_cases h2 : C2 a b
      · simp [h0, h1, h2]
      · by_cases h3 : C3 a b
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2, h3]

theorem klR_eq3 (a b : Nat) : klR (a, a+b) = 3 ↔ (¬ C0 a b ∧ ¬ C1 a b ∧ ¬ C2 a b ∧ C3 a b) := by
  rw [klR_val]; by_cases h0 : C0 a b
  · simp [h0]
  · by_cases h1 : C1 a b
    · simp [h0, h1]
    · by_cases h2 : C2 a b
      · simp [h0, h1, h2]
      · by_cases h3 : C3 a b
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2, h3]

/-! ## 2.  Zagnieżdżenie progów `I₁ ⊂ I₂` — potrzebne w KAŻDYM wierszu -/

theorem nest01 (a b : Nat) (ha : 1 ≤ a) : C0 a b → C1 a b := by
  intro h
  have hs : a + 2*b + 2 ≤ 3*a - 1 := by
    rcases Nat.lt_or_ge (a + 2*b + 2) (3*a) with hlt | hge
    · omega
    · exfalso
      have h1 : (3*a) * (3*a) ≤ (a+2*b+2) * (a+2*b+2) := Nat.mul_le_mul hge hge
      have e : (3*a) * (3*a) = 9 * (a*a) := by
        simp [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      rw [e] at h1
      have haa : 1 ≤ a * a := Nat.mul_le_mul ha ha
      simp only [C0] at h
      omega
  simp only [C0] at h
  simp only [C1]
  have e1 : (a+2*b+3)*(a+2*b+3) = (a+2*b+2)*(a+2*b+2) + 2*(a+2*b+2) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  have e2 : 5*((a+1)*(a+1)) = 5*(a*a) + 10*a + 5 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  omega

/-! ## 3.  WIERSZ `j = 3`:  `I₄(n) = A(I₃(n−1))`  — jedno źródło, odwzorowanie `childA` -/

theorem childA_inj (x y : Node) (h : childA x = childA y) : x = y := by
  simp only [childA, Prod.mk.injEq] at h
  exact Prod.ext h.1 (by omega)

theorem row3_mem (n : Nat) (hn : 1 ≤ n) (z : Node) :
    (z ∈ (run n).2.1 ∧ (8 ≤ z.1 && z.1 < z.2 && klR z == 3) = true)
      ↔ ∃ q, (q ∈ (run (n-1)).2.1 ∧ (8 ≤ q.1 && q.1 < q.2 && klR q == 2) = true)
             ∧ childA q = z := by
  constructor
  · rintro ⟨hz, hp⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨h8, hlt⟩, hcl⟩ := hp
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, 8 ≤ a ∧ 1 ≤ b ∧ z = (a, a + b) := by
      refine ⟨z.1, z.2 - z.1, by omega, by omega, ?_⟩
      have : z.1 + (z.2 - z.1) = z.2 := by omega
      rw [this]
    have hL : L a (a + b) = n := ((mem_gen_iff _ _).mp hz).2
    rw [klR_eq3] at hcl
    obtain ⟨hn0, hn1, hn2, h3⟩ := hcl
    -- `b = 1` dałoby klasę 0 (`b1_in_I1`) — sprzeczność z `¬C0`
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · exfalso; have hb1 : b = 1 := by omega
        subst hb1; exact hn0 (b1_in_I1 a ha)
      · exact h
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hc1 : 1 ≤ c := by omega
    -- klasa rodzica = 2
    have en1 : a + 2*(c+1) + 1 = a + 2*c + 3 := by omega
    have en0 : a + 2*(c+1) = a + 2*c + 2 := by omega
    have eex : (a+2*c+2)*(a+2*c+2) = (a+2*c+1)*(a+2*c+1) + 2*(a+2*c+1) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hqn1 : ¬ C1 a c := by
      simp only [C1]; simp only [C2, en1] at hn2; exact hn2
    have hqC2 : C2 a c := by
      simp only [C2]; simp only [C3, en0] at h3; omega
    have hqn0 : ¬ C0 a c := fun hh => hqn1 (nest01 a c (by omega) hh)
    -- poziom rodzica = n−1, przez A-LEMAT
    have hstrict : (a + 2*c + 3)^2 > 5*(a+1)^2 := by
      have e1 : (a + 2*c + 3)^2 = (a + 2*c + 3) * (a + 2*c + 3) := KW.sqp _
      have e2 : 5*(a+1)^2 = 5*((a+1)*(a+1)) := by rw [KW.sqp]
      have hne := nosq5 (a + 2*c + 3) (a+1) (by omega)
      simp only [C1] at hqn1
      omega
    have hstep := (A_lemat a c ha hc1).mpr hstrict
    have enorm : a + (c+1) = a + c + 1 := by omega
    rw [enorm] at hL
    have hqL : L a (a + c) = n - 1 := by omega
    refine ⟨(a, a + c), ⟨?_, ?_⟩, ?_⟩
    · exact (mem_gen_iff _ _).mpr ⟨by omega, hqL⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨ha, by omega⟩, (klR_eq2 a c).mpr ⟨hqn0, hqn1, hqC2⟩⟩
    · simp [childA, Nat.add_assoc]
  · rintro ⟨q, ⟨hq, hqp⟩, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqp
    obtain ⟨⟨h8, hlt⟩, hcl⟩ := hqp
    obtain ⟨a, c, ha, hc1, rfl⟩ : ∃ a c, 8 ≤ a ∧ 1 ≤ c ∧ q = (a, a + c) := by
      refine ⟨q.1, q.2 - q.1, by omega, by omega, ?_⟩
      have : q.1 + (q.2 - q.1) = q.2 := by omega
      rw [this]
    have hqL : L a (a + c) = n - 1 := ((mem_gen_iff _ _).mp hq).2
    rw [klR_eq2] at hcl
    obtain ⟨hqn0, hqn1, hqC2⟩ := hcl
    have hstrict : (a + 2*c + 3)^2 > 5*(a+1)^2 := by
      have hne := nosq5 (a + 2*c + 3) (a+1) (by omega)
      have e1 : (a + 2*c + 3)^2 = (a + 2*c + 3) * (a + 2*c + 3) := KW.sqp _
      have e2 : 5*(a+1)^2 = 5*((a+1)*(a+1)) := by rw [KW.sqp]
      simp only [C1] at hqn1
      omega
    have hstep := (A_lemat a c ha hc1).mpr hstrict
    have hzL : L a (a + (c+1)) = n := by
      have e : a + (c+1) = a + c + 1 := by omega
      rw [e]; omega
    have en1 : a + 2*(c+1) + 1 = a + 2*c + 3 := by omega
    have en0 : a + 2*(c+1) = a + 2*c + 2 := by omega
    have eex : (a+2*c+2)*(a+2*c+2) = (a+2*c+1)*(a+2*c+1) + 2*(a+2*c+1) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hn2 : ¬ C2 a (c+1) := by
      simp only [C2, en1]; simp only [C1] at hqn1; exact hqn1
    have h3 : C3 a (c+1) := by
      simp only [C3, en0]; simp only [C2] at hqC2; omega
    have hn1 : ¬ C1 a (c+1) := by
      simp only [C1]; simp only [C1] at hqn1
      have hmono : (a+2*c+3)*(a+2*c+3) ≤ (a+2*(c+1)+3)*(a+2*(c+1)+3) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hn0 : ¬ C0 a (c+1) := fun hh => hn1 (nest01 a (c+1) (by omega) hh)
    refine ⟨?_, ?_⟩
    · have e : childA (a, a + c) = (a, a + (c+1)) := by simp [childA, Nat.add_assoc]
      rw [e]; exact (mem_gen_iff _ _).mpr ⟨by omega, hzL⟩
    · have e : childA (a, a + c) = (a, a + (c+1)) := by simp [childA, Nat.add_assoc]
      rw [e]
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨ha, by omega⟩, (klR_eq3 a (c+1)).mpr ⟨hn0, hn1, hn2, h3⟩⟩

end A252864.DYN2

end

section
-- module _DYN2_W3
namespace A252864.DYN2
open A252864.Tree A252864.Seq

/-- **WIERSZ `j = 3` TWIERDZENIA `[R3]`:** `n₄′ = n₃`. -/
theorem row3 (n : Nat) (hn : 1 ≤ n) : vv klR n 3 = vv klR (n-1) 2 := by
  unfold vv
  refine LICZ.length_split1 _ _ childA
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup n))
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup (n-1))) childA_inj ?_
  intro z
  rw [LICZ.mem_filter_iff]
  rw [row3_mem n hn z]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, (LICZ.mem_filter_iff _ _ _).mpr hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, (LICZ.mem_filter_iff _ _ _).mp hq, rfl⟩
end A252864.DYN2

end

section
-- module _DYN2_Klasy
/-
  A252864 — _DYN2_Klasy.lean.   KLASY `I₁..I₅` WE WSPÓŁRZĘDNYCH `(a,b)`:
  zagnieżdżenia progów, siedem inkluzji `[D3]`, brak równości na progu `[D3.1]`.
  Lean 4.34.0-rc2, BEZ Mathlib.

  `klab` = kopia 1:1 `klasaR1` z `Sequence.lean:780-787`, tylko we współrzędnych
  `(a,b)` zamiast `(p.1, p.2 - p.1)`.

  ⚠️ Zakazane w tym pliku: `sorry`, `native_decide`, `axiom`, Mathlib.
-/

namespace A252864.DYN2

/-! ## 0.  Definicja klasy -/

/-- Kopia `klasaR1` (`Sequence.lean:780-787`) we współrzędnych `(a,b)`. -/
def klab (a b : Nat) : Fin 5 :=
  let x := a + 2 * b
  if (x + 2) * (x + 2) < 5 * (a * a) then 0
  else if (x + 3) * (x + 3) < 5 * ((a+1) * (a+1)) then 1
  else if (x + 1) * (x + 1) < 5 * ((a+1) * (a+1)) then 2
  else if x * x + 1 < 5 * ((a+1) * (a+1)) + 2 * x then 3
  else 4

/-- Ta sama funkcja sparametryzowana bezpośrednio przez `x` (a nie przez `b`).
    Dzięki temu dziecko A (`b ↦ b+1`) i dziecko B (`(a,b) ↦ (a+b, a)`) opisuje
    się tym samym predykatem z inną wartością `x`. -/
def klx (a x : Nat) : Fin 5 :=
  if (x + 2) * (x + 2) < 5 * (a * a) then 0
  else if (x + 3) * (x + 3) < 5 * ((a+1) * (a+1)) then 1
  else if (x + 1) * (x + 1) < 5 * ((a+1) * (a+1)) then 2
  else if x * x + 1 < 5 * ((a+1) * (a+1)) + 2 * x then 3
  else 4

theorem klab_klx (a b : Nat) : klab a b = klx a (a + 2 * b) := rfl

/-! ## 1.  Narzędzie: rozbijanie kwadratów bez `ring` (nie ma Mathlib) -/

/-- Jedyny „silnik" mnożenia w tym pliku.  Wszystko inne jest jego instancją. -/
theorem key (u v : Nat) : (u + v) * (u + v) = u * u + 2 * (u * v) + v * v := by
  have h1 : (u + v) * (u + v) = (u + v) * u + (u + v) * v := Nat.mul_add _ _ _
  have h2 : (u + v) * u = u * u + v * u := Nat.add_mul _ _ _
  have h3 : (u + v) * v = u * v + v * v := Nat.add_mul _ _ _
  have h4 : v * u = u * v := Nat.mul_comm _ _
  omega

/-- `(a+2b)² = a² + 4ab + 4b²`. -/
theorem sq_x (a b : Nat) : (a + 2 * b) * (a + 2 * b) = a * a + 4 * (a * b) + 4 * (b * b) := by
  have e1 := key a (2 * b)
  have e2 : a * (2 * b) = 2 * (a * b) := Nat.mul_left_comm a 2 b
  have e3 : (2 * b) * (2 * b) = 2 * (b * (2 * b)) := Nat.mul_assoc 2 b (2 * b)
  have e4 : b * (2 * b) = 2 * (b * b) := Nat.mul_left_comm b 2 b
  omega

/-- `(a+b)² = a² + 2ab + b²`. -/
theorem sq_ab (a b : Nat) : (a + b) * (a + b) = a * a + 2 * (a * b) + b * b := key a b

/-- `(a+1)² = a² + 2a + 1`. -/
theorem sq_a1 (a : Nat) : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
  have e1 := key a 1
  have e2 : a * 1 = a := Nat.mul_one a
  omega

/-! ## 2.  Trzy zagnieżdżenia progów (dla `1 ≤ a`) -/

/-- Pomocnicze: z `(x+2)² < 5a²` wynika `x < 3a` (dla dowolnego `a`).
    Gdyby `3a ≤ x`, to `9a² ≤ x² < 5a²` — sprzeczne już w ℕ. -/
theorem lt_3a_of_sq (a x : Nat) (h : (x + 2) * (x + 2) < 5 * (a * a)) : x < 3 * a := by
  rcases Nat.lt_or_ge x (3 * a) with hc | hle
  · exact hc
  exfalso
  have hm : (3 * a) * (3 * a) ≤ x * x := Nat.mul_le_mul hle hle
  have e1 : (3 * a) * (3 * a) = 3 * (a * (3 * a)) := Nat.mul_assoc 3 a (3 * a)
  have e2 : a * (3 * a) = 3 * (a * a) := Nat.mul_left_comm a 3 a
  have e3 := key x 2
  have e4 : x * 2 = 2 * x := Nat.mul_comm x 2
  omega

theorem nest_01 (a b : Nat) (ha : 1 ≤ a) :
    (a + 2 * b + 2) * (a + 2 * b + 2) < 5 * (a * a) →
    (a + 2 * b + 3) * (a + 2 * b + 3) < 5 * ((a + 1) * (a + 1)) := by
  intro h
  have hlt := lt_3a_of_sq a (a + 2 * b) h
  have e2 := key (a + 2 * b) 2
  have e3 := key (a + 2 * b) 3
  have f2 : (a + 2 * b) * 2 = 2 * (a + 2 * b) := Nat.mul_comm _ 2
  have f3 : (a + 2 * b) * 3 = 3 * (a + 2 * b) := Nat.mul_comm _ 3
  have ea := sq_a1 a
  omega

theorem nest_12 (a b : Nat) (ha : 1 ≤ a) :
    (a + 2 * b + 3) * (a + 2 * b + 3) < 5 * ((a + 1) * (a + 1)) →
    (a + 2 * b + 1) * (a + 2 * b + 1) < 5 * ((a + 1) * (a + 1)) := by
  intro h
  have e3 := key (a + 2 * b) 3
  have e1 := key (a + 2 * b) 1
  have f3 : (a + 2 * b) * 3 = 3 * (a + 2 * b) := Nat.mul_comm _ 3
  have f1 : (a + 2 * b) * 1 = a + 2 * b := Nat.mul_one _
  omega

theorem nest_23 (a b : Nat) (ha : 1 ≤ a) :
    (a + 2 * b + 1) * (a + 2 * b + 1) < 5 * ((a + 1) * (a + 1)) →
    (a + 2 * b) * (a + 2 * b) + 1 < 5 * ((a + 1) * (a + 1)) + 2 * (a + 2 * b) := by
  intro h
  have e1 := key (a + 2 * b) 1
  have f1 : (a + 2 * b) * 1 = a + 2 * b := Nat.mul_one _
  omega

/-! ### 2b.  Te same zagnieżdżenia dla dowolnego `x` (potrzebne dla dzieci) -/

theorem nest01x (a x : Nat) :
    (x + 2) * (x + 2) < 5 * (a * a) → (x + 3) * (x + 3) < 5 * ((a + 1) * (a + 1)) := by
  intro h
  have hlt := lt_3a_of_sq a x h
  have e2 := key x 2
  have e3 := key x 3
  have f2 : x * 2 = 2 * x := Nat.mul_comm _ 2
  have f3 : x * 3 = 3 * x := Nat.mul_comm _ 3
  have ea := sq_a1 a
  omega

theorem nest12x (a x : Nat) :
    (x + 3) * (x + 3) < 5 * ((a + 1) * (a + 1)) → (x + 1) * (x + 1) < 5 * ((a + 1) * (a + 1)) := by
  intro h
  have e3 := key x 3
  have e1 := key x 1
  have f3 : x * 3 = 3 * x := Nat.mul_comm _ 3
  have f1 : x * 1 = x := Nat.mul_one _
  omega

theorem nest23x (a x : Nat) :
    (x + 1) * (x + 1) < 5 * ((a + 1) * (a + 1)) →
    x * x + 1 < 5 * ((a + 1) * (a + 1)) + 2 * x := by
  intro h
  have e1 := key x 1
  have f1 : x * 1 = x := Nat.mul_one _
  omega

/-! ## 3.  Charakteryzacja `klx` — jedno pełne rozgałęzienie, potem pięć `iff` -/

theorem klx_cases (a x : Nat) :
    (klx a x = 0 ∧ (x + 2) * (x + 2) < 5 * (a * a))
    ∨ (klx a x = 1 ∧ ¬((x + 2) * (x + 2) < 5 * (a * a))
        ∧ (x + 3) * (x + 3) < 5 * ((a + 1) * (a + 1)))
    ∨ (klx a x = 2 ∧ ¬((x + 3) * (x + 3) < 5 * ((a + 1) * (a + 1)))
        ∧ (x + 1) * (x + 1) < 5 * ((a + 1) * (a + 1)))
    ∨ (klx a x = 3 ∧ ¬((x + 1) * (x + 1) < 5 * ((a + 1) * (a + 1)))
        ∧ x * x + 1 < 5 * ((a + 1) * (a + 1)) + 2 * x)
    ∨ (klx a x = 4 ∧ ¬(x * x + 1 < 5 * ((a + 1) * (a + 1)) + 2 * x)) := by
  unfold klx
  rcases Nat.lt_or_ge ((x + 2) * (x + 2)) (5 * (a * a)) with h0 | h0
  · exact Or.inl ⟨if_pos h0, h0⟩
  have n0 : ¬((x + 2) * (x + 2) < 5 * (a * a)) := Nat.not_lt.mpr h0
  rw [if_neg n0]
  rcases Nat.lt_or_ge ((x + 3) * (x + 3)) (5 * ((a + 1) * (a + 1))) with h1 | h1
  · exact Or.inr (Or.inl ⟨if_pos h1, n0, h1⟩)
  have n1 : ¬((x + 3) * (x + 3) < 5 * ((a + 1) * (a + 1))) := Nat.not_lt.mpr h1
  rw [if_neg n1]
  rcases Nat.lt_or_ge ((x + 1) * (x + 1)) (5 * ((a + 1) * (a + 1))) with h2 | h2
  · exact Or.inr (Or.inr (Or.inl ⟨if_pos h2, n1, h2⟩))
  have n2 : ¬((x + 1) * (x + 1) < 5 * ((a + 1) * (a + 1))) := Nat.not_lt.mpr h2
  rw [if_neg n2]
  rcases Nat.lt_or_ge (x * x + 1) (5 * ((a + 1) * (a + 1)) + 2 * x) with h3 | h3
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨if_pos h3, n2, h3⟩)))
  have n3 : ¬(x * x + 1 < 5 * ((a + 1) * (a + 1)) + 2 * x) := Nat.not_lt.mpr h3
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨if_neg n3, n3⟩)))

theorem klx_0 (a x : Nat) : klx a x = 0 ↔ (x + 2) * (x + 2) < 5 * (a * a) := by
  constructor
  · intro h
    rcases klx_cases a x with ⟨_, c⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · exact c
    all_goals (rw [h] at e; exact absurd e (by decide))
  · intro c
    rcases klx_cases a x with ⟨e, _⟩ | ⟨_, n, _⟩ | ⟨_, n, _⟩ | ⟨_, n, _⟩ | ⟨_, n⟩
    · exact e
    · exact absurd c n
    · exact absurd (nest01x a x c) n
    · exact absurd (nest12x a x (nest01x a x c)) n
    · exact absurd (nest23x a x (nest12x a x (nest01x a x c))) n

theorem klx_1 (a x : Nat) :
    klx a x = 1 ↔ ¬((x + 2) * (x + 2) < 5 * (a * a))
      ∧ (x + 3) * (x + 3) < 5 * ((a + 1) * (a + 1)) := by
  constructor
  · intro h
    rcases klx_cases a x with ⟨e, _⟩ | ⟨_, c⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · rw [h] at e; exact absurd e (by decide)
    · exact c
    all_goals (rw [h] at e; exact absurd e (by decide))
  · rintro ⟨c0, c1⟩
    rcases klx_cases a x with ⟨_, c⟩ | ⟨e, _⟩ | ⟨_, n, _⟩ | ⟨_, n, _⟩ | ⟨_, n⟩
    · exact absurd c c0
    · exact e
    · exact absurd c1 n
    · exact absurd (nest12x a x c1) n
    · exact absurd (nest23x a x (nest12x a x c1)) n

theorem klx_2 (a x : Nat) :
    klx a x = 2 ↔ ¬((x + 3) * (x + 3) < 5 * ((a + 1) * (a + 1)))
      ∧ (x + 1) * (x + 1) < 5 * ((a + 1) * (a + 1)) := by
  constructor
  · intro h
    rcases klx_cases a x with ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, c⟩ | ⟨e, _⟩ | ⟨e, _⟩
    · rw [h] at e; exact absurd e (by decide)
    · rw [h] at e; exact absurd e (by decide)
    · exact c
    all_goals (rw [h] at e; exact absurd e (by decide))
  · rintro ⟨c1, c2⟩
    rcases klx_cases a x with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨e, _⟩ | ⟨_, n, _⟩ | ⟨_, n⟩
    · exact absurd (nest01x a x c) c1
    · exact absurd c c1
    · exact e
    · exact absurd c2 n
    · exact absurd (nest23x a x c2) n

theorem klx_3 (a x : Nat) :
    klx a x = 3 ↔ ¬((x + 1) * (x + 1) < 5 * ((a + 1) * (a + 1)))
      ∧ x * x + 1 < 5 * ((a + 1) * (a + 1)) + 2 * x := by
  constructor
  · intro h
    rcases klx_cases a x with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, c⟩ | ⟨e, _⟩
    · rw [h] at e; exact absurd e (by decide)
    · rw [h] at e; exact absurd e (by decide)
    · rw [h] at e; exact absurd e (by decide)
    · exact c
    · rw [h] at e; exact absurd e (by decide)
  · rintro ⟨c2, c3⟩
    rcases klx_cases a x with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨e, _⟩ | ⟨_, n⟩
    · exact absurd (nest12x a x (nest01x a x c)) c2
    · exact absurd (nest12x a x c) c2
    · exact absurd c c2
    · exact e
    · exact absurd c3 n

theorem klx_4 (a x : Nat) :
    klx a x = 4 ↔ ¬(x * x + 1 < 5 * ((a + 1) * (a + 1)) + 2 * x) := by
  constructor
  · intro h
    rcases klx_cases a x with ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨e, _⟩ | ⟨_, c⟩
    · rw [h] at e; exact absurd e (by decide)
    · rw [h] at e; exact absurd e (by decide)
    · rw [h] at e; exact absurd e (by decide)
    · rw [h] at e; exact absurd e (by decide)
    · exact c
  · intro c3
    rcases klx_cases a x with ⟨_, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨_, _, c⟩ | ⟨e, _⟩
    · exact absurd (nest23x a x (nest12x a x (nest01x a x c))) c3
    · exact absurd (nest23x a x (nest12x a x c)) c3
    · exact absurd (nest23x a x c) c3
    · exact absurd c c3
    · exact e

/-! ## 4.  `[D3.1]` — brak równości na progu:  `m² ≠ 5n²` dla `n ≥ 1`

Nieskończone schodzenie.  `5 ∣ m²  →  5 ∣ m` dostajemy przez rozbiór `m % 5`
(reszty `1,2,3,4` dają `m² % 5 ∈ {1,4}`), a nie przez pierwszość 5 z Mathlib. -/

theorem descent : ∀ m : Nat, ∀ n : Nat, m * m = 5 * (n * n) → n = 0 := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro n h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact hn
    exfalso
    have hnn : 1 * 1 ≤ n * n := Nat.mul_le_mul hn hn
    have hnm : n < m := by
      rcases Nat.lt_or_ge n m with hlt | hge
      · exact hlt
      · exfalso
        have hle : m * m ≤ n * n := Nat.mul_le_mul hge hge
        omega
    obtain ⟨q, r, hq, hr⟩ : ∃ q r, m = 5 * q + r ∧ r < 5 :=
      ⟨m / 5, m % 5, (Nat.div_add_mod m 5).symm, Nat.mod_lt _ (by decide)⟩
    have hexp := key (5 * q) r
    have e1 : (5 * q) * (5 * q) = 5 * (q * (5 * q)) := Nat.mul_assoc 5 q (5 * q)
    have e2 : q * (5 * q) = 5 * (q * q) := Nat.mul_left_comm q 5 q
    have e3 : (5 * q) * r = 5 * (q * r) := Nat.mul_assoc 5 q r
    have hmm : m * m = (5 * q + r) * (5 * q + r) := by rw [← hq]
    have hr0 : r = 0 := by
      rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 by omega) with h' | h' | h' | h' | h'
      · exact h'
      all_goals (subst h'; omega)
    subst hr0
    have hq2 : n * n = 5 * (q * q) := by omega
    have hq0 : q = 0 := ih n hnm q hq2
    subst hq0
    omega

theorem no_sq5 (m n : Nat) (hn : 1 ≤ n) : m * m ≠ 5 * (n * n) := by
  intro h
  have := descent m n h
  omega

/-! ### 4b.  Trzy ostre wersje progów (`<` zamiast `≤`), z `no_sq5` -/

/-- Próg `I₁` nigdy nie jest osiągany z równością (`a ≥ 1`). -/
theorem ne_c0 (a b : Nat) (ha : 1 ≤ a) :
    (a + 2 * b + 2) * (a + 2 * b + 2) ≠ 5 * (a * a) := no_sq5 _ a ha

/-- Próg `I₃` nigdy nie jest osiągany z równością. -/
theorem ne_c2 (a b : Nat) :
    (a + 2 * b + 1) * (a + 2 * b + 1) ≠ 5 * ((a + 1) * (a + 1)) :=
  no_sq5 _ (a + 1) (by omega)

/-- Próg `I₄` nigdy nie jest osiągany z równością — to jest `(x−1)² ≠ 5(a+1)²`. -/
theorem ne_c3 (a b : Nat) (hx : 1 ≤ a + 2 * b) :
    (a + 2 * b) * (a + 2 * b) + 1 ≠ 5 * ((a + 1) * (a + 1)) + 2 * (a + 2 * b) := by
  intro heq
  obtain ⟨w, hw⟩ : ∃ w, a + 2 * b = w + 1 := ⟨a + 2 * b - 1, by omega⟩
  rw [hw] at heq
  have ew := key w 1
  exact no_sq5 w (a + 1) (by omega) (by omega)

/-! ## 5.  Dzieci we współrzędnych `(a,b)` przełożone na `klx` -/


/-- B-dziecko: `(a,b) ↦ (a+b, a)`, czyli `a ↦ a+b`, `x ↦ 3a+b`. -/
theorem klab_B (a b : Nat) : klab (a + b) a = klx (a + b) (3 * a + b) := by
  rw [klab_klx]
  congr 1
  all_goals omega

/-- `(3a+b)² = 9a² + 6ab + b²`. -/
theorem sq_3ab (a b : Nat) :
    (3 * a + b) * (3 * a + b) = 9 * (a * a) + 6 * (a * b) + b * b := by
  have e1 := key (3 * a) b
  have e2 : (3 * a) * (3 * a) = 3 * (a * (3 * a)) := Nat.mul_assoc 3 a (3 * a)
  have e3 : a * (3 * a) = 3 * (a * a) := Nat.mul_left_comm a 3 a
  have e4 : (3 * a) * b = 3 * (a * b) := Nat.mul_assoc 3 a b
  omega

/-! ## 6.  SIEDEM INKLUZJI `[D3]` -/

theorem D3_B_I2 (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) :
    klab a b = 1 → klab (a + b) a = 2 := by
  intro h
  rw [klab_klx] at h
  obtain ⟨hn0, hc1⟩ := (klx_1 a (a + 2 * b)).mp h
  have hc2 := nest12x a (a + 2 * b) hc1
  have hs0 := ne_c0 a b (by omega)
  rw [klab_B]
  refine (klx_2 (a + b) (3 * a + b)).mpr ⟨?_, ?_⟩
  all_goals
    have kb1 := key (3 * a + b) 1
    have kb2 := key (3 * a + b) 2
    have kb3 := key (3 * a + b) 3
    have kb0 := sq_3ab a b
    have kab := sq_ab a b
    have kab1 := sq_a1 (a + b)
    have kp1 := key (a + 2 * b) 1
    have kp2 := key (a + 2 * b) 2
    have kp3 := key (a + 2 * b) 3
    have kpx := sq_x a b
    have ea := sq_a1 a
    omega


theorem D3_B_I3 (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) :
    klab a b = 2 → klab (a + b) a = 2 := by
  intro h
  rw [klab_klx] at h
  obtain ⟨hn1, hc2⟩ := (klx_2 a (a + 2 * b)).mp h
  have hn0 : ¬((a + 2 * b + 2) * (a + 2 * b + 2) < 5 * (a * a)) :=
    fun hc0 => hn1 (nest01x a (a + 2 * b) hc0)
  have hs0 := ne_c0 a b (by omega)
  rw [klab_B]
  refine (klx_2 (a + b) (3 * a + b)).mpr ⟨?_, ?_⟩
  all_goals
    have kb1 := key (3 * a + b) 1
    have kb2 := key (3 * a + b) 2
    have kb3 := key (3 * a + b) 3
    have kb0 := sq_3ab a b
    have kab := sq_ab a b
    have kab1 := sq_a1 (a + b)
    have kp1 := key (a + 2 * b) 1
    have kp2 := key (a + 2 * b) 2
    have kp3 := key (a + 2 * b) 3
    have kpx := sq_x a b
    have ea := sq_a1 a
    omega


theorem D3_B_I4 (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) :
    klab a b = 3 → klab (a + b) a = 1 := by
  intro h
  rw [klab_klx] at h
  obtain ⟨hn2, hc3⟩ := (klx_3 a (a + 2 * b)).mp h
  have hs2 := ne_c2 a b
  rw [klab_B]
  refine (klx_1 (a + b) (3 * a + b)).mpr ⟨?_, ?_⟩
  all_goals
    have kb1 := key (3 * a + b) 1
    have kb2 := key (3 * a + b) 2
    have kb3 := key (3 * a + b) 3
    have kb0 := sq_3ab a b
    have kab := sq_ab a b
    have kab1 := sq_a1 (a + b)
    have kp1 := key (a + 2 * b) 1
    have kp2 := key (a + 2 * b) 2
    have kp3 := key (a + 2 * b) 3
    have kpx := sq_x a b
    have ea := sq_a1 a
    omega


theorem D3_B_I5 (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) :
    klab a b = 4 → klab (a + b) a = 0 := by
  intro h
  rw [klab_klx] at h
  have hn3 := (klx_4 a (a + 2 * b)).mp h
  have hs3 := ne_c3 a b (by omega)
  rw [klab_B]
  refine (klx_0 (a + b) (3 * a + b)).mpr ?_
  have kb2 := key (3 * a + b) 2
  have kb0 := sq_3ab a b
  have kab := sq_ab a b
  have kp1 := key (a + 2 * b) 1
  have kpx := sq_x a b
  have ea := sq_a1 a
  omega

end A252864.DYN2

end

section
-- module _DYN2_B
/-
  A252864 — `_DYN2_B.lean`.  INFRASTRUKTURA WIERSZY B (`j = 0,1,2`) twierdzenia `[R3]`.
  ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.

  🔑 ZDANIE PORZĄDKUJĄCE CAŁY ROZBIÓR (zmierzone: 0 kontrprzykładów na a,b < 900):
      klasa ∈ {0,1,2} ⇒ rodzicem-drzewowym jest B-rodzic
      klasa ∈ {3,4}   ⇒ rodzicem-drzewowym jest A-rodzic
  bo `klasa ≤ 2 ⟺ C2(a,b)`, a `C2` to DOKŁADNIE zaprzeczenie warunku A-LEMATU.
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-- Most między moim `klR` (na węzłach) a `klab` z `_DYN2_Klasy` (na `(a,b)`). -/
theorem klR_klab (a b : Nat) : klR (a, a + b) = klab a b := by simp [klR, klab]

theorem childB_inj (x y : Node) (h : childB x = childB y) : x = y := by
  simp only [childB, Prod.mk.injEq] at h
  exact Prod.ext (by omega) h.1

/-! ## Pozostałe charakteryzacje klas -/

theorem klR_eq0 (a b : Nat) : klR (a, a+b) = 0 ↔ C0 a b := by
  rw [klR_val]; by_cases h0 : C0 a b
  · simp [h0]
  · by_cases h1 : C1 a b
    · simp [h0, h1]
    · by_cases h2 : C2 a b
      · simp [h0, h1, h2]
      · by_cases h3 : C3 a b
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2, h3]

theorem klR_eq1 (a b : Nat) : klR (a, a+b) = 1 ↔ (¬ C0 a b ∧ C1 a b) := by
  rw [klR_val]; by_cases h0 : C0 a b
  · simp [h0]
  · by_cases h1 : C1 a b
    · simp [h0, h1]
    · by_cases h2 : C2 a b
      · simp [h0, h1, h2]
      · by_cases h3 : C3 a b
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2, h3]

theorem klR_eq4 (a b : Nat) (ha : 1 ≤ a) : klR (a, a+b) = 4 ↔ ¬ C3 a b := by
  rw [klR_val]; by_cases h0 : C0 a b
  · simp [h0]; exact nest_23 a b (by omega) (nest_12 a b (by omega) (nest_01 a b (by omega) h0))
  · by_cases h1 : C1 a b
    · simp [h0, h1]; exact nest_23 a b (by omega) (nest_12 a b (by omega) h1)
    · by_cases h2 : C2 a b
      · simp [h0, h1, h2]; exact nest_23 a b (by omega) h2
      · by_cases h3 : C3 a b
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2, h3]

/-- **Klasa ≤ 2 ⟺ `C2`.**  Zdanie porządkujące rozbiór. -/
theorem class_le2_iff (a b : Nat) (ha : 1 ≤ a) :
    (klR (a,a+b) = 0 ∨ klR (a,a+b) = 1 ∨ klR (a,a+b) = 2) ↔ C2 a b := by
  rw [klR_eq0, klR_eq1, klR_eq2]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨_, _, h⟩)
    · exact nest_12 a b ha (nest_01 a b ha h)
    · exact nest_12 a b ha h
    · exact h
  · intro h2
    by_cases h0 : C0 a b
    · exact Or.inl h0
    · by_cases h1 : C1 a b
      · exact Or.inr (Or.inl ⟨h0, h1⟩)
      · exact Or.inr (Or.inr ⟨h0, h1, h2⟩)

/-! ## Który rodzic — rozstrzygnięcie przez A-LEMAT -/

/-- **Rodzicem-drzewowym jest B-rodzic ⟺ `C2(a,b)`** (dla `b ≥ 2`; przy `b = 1`
    oba rodzice i tak leżą poza `R`). -/
theorem parent_B_iff (a b : Nat) (ha : 8 ≤ a) (hb : 2 ≤ b) :
    tparent a (a + b) = (b, a) ↔ C2 a b := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hc1 : 1 ≤ c := by omega
  have enorm : a + (c + 1) = a + c + 1 := by omega
  have hA := parent_A_iff a c ha hc1
  rw [← enorm] at hA
  -- `(a+2c+3)² > 5(a+1)²` ⟺ `¬ C2 a (c+1)`
  have eC2 : C2 a (c+1) ↔ (a + 2*c + 3) * (a + 2*c + 3) < 5*((a+1)*(a+1)) := by
    have e : a + 2*(c+1) + 1 = a + 2*c + 3 := by omega
    simp only [C2, e]
  have hne := nosq5 (a + 2*c + 3) (a+1) (by omega)
  have esq1 : (a + 2*c + 3)^2 = (a + 2*c + 3) * (a + 2*c + 3) := KW.sqp _
  have esq2 : (a+1)^2 = (a+1)*(a+1) := KW.sqp _
  have hdist : ¬ ((a, a + (c+1) - 1) = (c+1, a)) := by
    intro h
    have h1 : a = c + 1 := congrArg Prod.fst h
    have h2 : a + (c+1) - 1 = a := congrArg Prod.snd h
    omega
  have hcases := tparent_cases a (c+1)
  constructor
  · intro hB
    rw [eC2]
    rcases Nat.lt_or_ge ((a + 2*c + 3) * (a + 2*c + 3)) (5*((a+1)*(a+1))) with h | h
    · exact h
    · exfalso
      have : tparent a (a + (c+1)) = (a, a + (c+1) - 1) := by
        have := hA.mpr (by omega)
        have e2 : a + (c+1) - 1 = a + c := by omega
        rw [e2]; exact this
      rw [hB] at this
      exact hdist this.symm
  · intro hC
    rw [eC2] at hC
    rcases hcases with h | h
    · exfalso
      have e2 : a + (c+1) - 1 = a + c := by omega
      rw [e2] at h
      have := hA.mp h
      omega
    · exact h

/-! ## `[R3.1]` ogon — siedem węzłów napływu leży w `I₁` (`MOST.md:388-395`) -/

theorem C0_tail (m c : Nat) (h2 : 2 ≤ c) (h7 : c ≤ 7) : C0 (m + 7 + c) c := by
  have hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl <;>
    (simp only [C0, Nat.mul_add, Nat.add_mul]; omega)

end A252864.DYN2

end

section
-- module _DYN2_Naplyw
/-
  A252864 — `_DYN2_Naplyw.lean`.  `[M6]` / `[R3.1]` — ZBIÓR NAPŁYWU TO DOKŁADNIE 7 WĘZŁÓW.
  Lean 4, BEZ Mathlib.
  ⛔ ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.

  WSPÓŁRZĘDNE.  Węzeł zapisujemy jako parę `(j,k)`; `(a,b)` to `(j, k−j)`, czyli `(j,k) = (a, a+b)`.
  Region `R := {a ≥ 8 ∧ b ≥ 1}` = `{p : 8 ≤ p.1 ∧ p.1 < p.2}`.
  A-rodzic `(a,b) ↦ (a, b−1)`  ·  B-rodzic `(a,b) ↦ (b, a−b)`.
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-! ## 0.  Rodzic-drzewowy węzła `(a, a+b)` — rozwinięcie `if` w koordynatach `(a,b)` -/

/-- `tparent` w koordynatach `(a,b)`: A-rodzic to `(a, a+b−1)`, B-rodzic to `(b, a)`. -/
theorem tparent_ab (a b : Nat) :
    tparent a (a + b)
      = if a < a + b ∧ L a (a + b - 1) + 1 = L a (a + b) then (a, a + b - 1) else (b, a) := by
  have e : a + b - a = b := by omega
  simp only [tparent, e]

/-! ## 1.  Węzły, dla których lemat wierszowy `kappa_row` NIE ma przesłanki `2b ≤ a`

`kappa_row` wymaga `2*d ≤ c`.  Dla `a ≥ 8`, `1 ≤ b ≤ 7` przesłanka zawodzi tylko na
DWUNASTU węzłach — i wszystkie leżą na poziomie `< 10`, więc `hn : 10 ≤ n` je wycina.
(Zmierzone w Pythonie przed dowodem: `L 8 13 = 7 … L 13 20 = 9`, maksimum 9.) -/

set_option maxHeartbeats 4000000 in
theorem male_wezly (a b : Nat) (ha : 8 ≤ a) (hb : 1 ≤ b) (hb7 : b ≤ 7) (hlt : a < 2 * b) :
    L a (a + b) < 10 := by
  have hcase :
      (a = 8 ∧ b = 5) ∨ (a = 9 ∧ b = 5) ∨ (a = 8 ∧ b = 6) ∨ (a = 9 ∧ b = 6)
      ∨ (a = 10 ∧ b = 6) ∨ (a = 11 ∧ b = 6) ∨ (a = 8 ∧ b = 7) ∨ (a = 9 ∧ b = 7)
      ∨ (a = 10 ∧ b = 7) ∨ (a = 11 ∧ b = 7) ∨ (a = 12 ∧ b = 7) ∨ (a = 13 ∧ b = 7) := by
    omega
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [L]

/-! ## 2.  `kap` maleje o 1 na `d = 1..7`

`kap = 5,6,5,4,3,2,1,0` (to `κ+4`, `MOST.md:100`).  Od `d = 1` w górę jest ŚCIŚLE MALEJĄCA —
i to jest cały powód, dla którego A-rodzic nie jest rodzicem-drzewowym przy `2 ≤ b ≤ 7`:
warunek A żąda WZROSTU `ℓ` o 1, a wiersz maleje. -/

theorem kap_dec (c : Nat) (hc : 1 ≤ c) (h7 : c ≤ 6) : kap (c + 1) + 1 = kap c := by
  have h : c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [kap]

/-! ## 3.  Poziom WYZNACZA `a` — lemat wierszowy [M5.1] zamiast lematu kolumnowego [M2.2]

⚠️ Tu jest odejście od planu.  Plan przewidywał `col_one` na B-rodzicu (kolumna `b`, poziom `n−1`).
To NIE PRZECHODZI dla `b = 7`, `n = 10`: `col_one` żąda `prog 7 = 10 ≤ n−1 = 9` — fałsz —
i wniosek też byłby fałszywy, bo `L 7 8 = 9` ORAZ `L 7 14 = 9` (dwa węzły, nie jeden).
Zamiast tego `kappa_row` daje `a` wprost z `(n,b)`, jednym rachunkiem dla wszystkich `b = 1..7`. -/

/-- Dla `a ≥ 8`, `1 ≤ b ≤ 7` na poziomie `n ≥ 10`: przesłanka `2b ≤ a` jest DARMOWA,
    a poziom spełnia `n + 4 = a + kap b`. -/
theorem kappa_ab (n a b : Nat) (hn : 10 ≤ n) (ha : 8 ≤ a) (hb : 1 ≤ b) (hb7 : b ≤ 7)
    (hL : L a (a + b) = n) : 2 * b ≤ a ∧ n + 4 = a + kap b := by
  have h2b : 2 * b ≤ a := by
    rcases Nat.lt_or_ge a (2 * b) with hlt | hge
    · have hm := male_wezly a b ha hb hb7 hlt
      omega
    · exact hge
  refine ⟨h2b, ?_⟩
  have h := kappa_row b hb7 a (by omega) h2b
  omega

/-- **Prawa strona tezy jest WYMUSZONA przez `b ≤ 7`** — `a` nie ma swobody. -/
theorem a_wyznaczone (n a b : Nat) (hn : 10 ≤ n) (ha : 8 ≤ a) (hb : 1 ≤ b) (hb7 : b ≤ 7)
    (hL : L a (a + b) = n) :
    (b = 1 ∧ a = n - 2) ∨ (2 ≤ b ∧ b ≤ 7 ∧ a = n + b - 3) := by
  have h := (kappa_ab n a b hn ha hb hb7 hL).2
  have hc : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [kap] at h; omega)

/-- **Przy `2 ≤ b ≤ 7` A-rodzic NIE jest rodzicem-drzewowym.**  Wiersz maleje, warunek A żąda wzrostu. -/
theorem A_nie_dziala (a b : Nat) (ha : 8 ≤ a) (hb2 : 2 ≤ b) (hb7 : b ≤ 7) (h2b : 2 * b ≤ a) :
    ¬ (L a (a + b - 1) + 1 = L a (a + b)) := by
  have h1 := kappa_row b hb7 a (by omega) h2b
  have h2 := kappa_row (b - 1) (by omega) a (by omega) (by omega)
  have e : a + (b - 1) = a + b - 1 := by omega
  rw [e] at h2
  have h3 := kap_dec (b - 1) (by omega) (by omega)
  have e2 : b - 1 + 1 = b := by omega
  rw [e2] at h3
  omega

/-! ## 4.  Na przekątnej `a = b` rodzicem-drzewowym JEST A-rodzic

To jest jedyne miejsce, w którym potrzebny jest A-LEMAT (przez `R2_A`).  Bez tego węzeł
`(a,a)` z `a ≥ 8` miałby B-rodzica `(a, 0)` — czyli w `(j,k)` parę `(a,a)`, która NIE leży
w `R` (brak `p.1 < p.2`) — i punkt (1) rozbioru by padł. -/

theorem A_dziala_na_przekatnej (a : Nat) (ha : 8 ≤ a) :
    L a (a + a - 1) + 1 = L a (a + a) := by
  have hR := R2_A a (a - 1) ha (by omega)
  have e1 : a + (a - 1) = a + a - 1 := by omega
  rw [e1] at hR
  have e2 : a + a - 1 + 1 = a + a := by omega
  rw [e2] at hR
  have e3 : a + 2 * (a - 1) + 3 = 3 * a + 1 := by omega
  rw [e3] at hR
  have hsq : (3 * a + 1) ^ 2 > 5 * (a + 1) ^ 2 := by
    rw [KW.sqp, KW.sqp]
    have h8 : 8 * a ≤ a * a := Nat.mul_le_mul_right a ha
    have ea : (3 * a + 1) * (3 * a + 1) = 9 * (a * a) + 6 * a + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      rw [KW.c33 a]
      omega
    have eb : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
      omega
    rw [ea, eb]
    omega
  have ht := tchild_iff_A a (a + a - 1) (by omega)
  rw [e2] at ht
  exact (ht.mp (hR.mpr hsq)).symm

/-! ## 5.  Rodzic-drzewowy: rozstrzygnięcie gałęzi -/

/-- Gdy warunek A zawodzi, rodzicem-drzewowym jest B-rodzic `(b, a)`. -/
theorem tparent_B (a b : Nat) (hcond : ¬ (L a (a + b - 1) + 1 = L a (a + b))) :
    tparent a (a + b) = (b, a) := by
  rw [tparent_ab, if_neg]
  intro h
  exact hcond h.2

/-- Gdy warunek A działa (i `b ≥ 1`), rodzicem-drzewowym jest A-rodzic `(a, a+b−1)`. -/
theorem tparent_A (a b : Nat) (hb : 1 ≤ b) (hcond : L a (a + b - 1) + 1 = L a (a + b)) :
    tparent a (a + b) = (a, a + b - 1) := by
  rw [tparent_ab, if_pos ⟨by omega, hcond⟩]

/-! ## 6.  `[M6]` / `[R3.1]` — TEZA GŁÓWNA -/

/-- Rodzic-drzewowy węzła `(a,b)` leży w regionie `R = {8 ≤ p.1 ∧ p.1 < p.2}`. -/
def wRodzic (a b : Nat) : Prop :=
  8 ≤ (tparent a (a + b)).1 ∧ (tparent a (a + b)).1 < (tparent a (a + b)).2

/-- **`b ≤ 7` ⇒ NAPŁYW.**  Przy `b = 1` oba możliwe rodziców wypadają z `R`
    (A-rodzic ma `p.1 = p.2`, B-rodzic ma `p.1 = 1 < 8`); przy `2 ≤ b ≤ 7`
    warunek A zawodzi (wiersz maleje), więc rodzicem jest B-rodzic `(b,a)` z `b ≤ 7 < 8`. -/
theorem naplyw_maleB (n a b : Nat) (hn : 10 ≤ n) (ha : 8 ≤ a) (hb : 1 ≤ b) (hb7 : b ≤ 7)
    (hL : L a (a + b) = n) : ¬ wRodzic a b := by
  have h2b := (kappa_ab n a b hn ha hb hb7 hL).1
  intro hw
  simp only [wRodzic] at hw
  rcases Nat.lt_or_ge 1 b with hb2 | hb1
  · -- `2 ≤ b ≤ 7`: B-rodzic `(b, a)`, a `8 ≤ b` jest fałszem
    rw [tparent_B a b (A_nie_dziala a b ha (by omega) hb7 h2b)] at hw
    omega
  · -- `b = 1`
    have hbe : b = 1 := by omega
    subst hbe
    by_cases hcond : L a (a + 1 - 1) + 1 = L a (a + 1)
    · rw [tparent_A a 1 (by omega) hcond] at hw
      -- A-rodzic to `(a, a+1−1) = (a, a)`: brak `p.1 < p.2`
      omega
    · rw [tparent_B a 1 hcond] at hw
      -- B-rodzic to `(1, a)`: brak `8 ≤ p.1`
      omega

/-- **`b ≥ 8` ⇒ BRAK NAPŁYWU.**  A-rodzic `(a, a+b−1)` zawsze leży w `R`; B-rodzic `(b,a)`
    też, bo `b ≥ 8` i `b < a` — a `b = a` jest wykluczone przez `A_dziala_na_przekatnej`. -/
theorem duze_b_ma_rodzica (a b : Nat) (ha : 8 ≤ a) (hb8 : 8 ≤ b) : wRodzic a b := by
  simp only [wRodzic]
  by_cases hcond : L a (a + b - 1) + 1 = L a (a + b)
  · rw [tparent_A a b (by omega) hcond]
    exact ⟨by omega, by omega⟩
  · rw [tparent_B a b hcond]
    refine ⟨by omega, ?_⟩
    -- `b ≤ a` z `tparent_le`; `b = a` przeczy `A_dziala_na_przekatnej`
    have hle := tparent_le a (a + b) (by omega) (by omega)
    rw [tparent_B a b hcond] at hle
    have hne : b ≠ a := by
      intro he
      subst he
      exact hcond (A_dziala_na_przekatnej b hb8)
    show b < a
    omega

/-- **[M6] / [R3.1] — ZBIÓR NAPŁYWU TO DOKŁADNIE SIEDEM WĘZŁÓW.**
    Węzeł `(a,b)` regionu `R` z poziomu `n ≥ 10` ma rodzica-drzewowego POZA `R`
    wtedy i tylko wtedy, gdy należy do `W(n) = {(n−2,1)} ∪ {(n+c−3, c) : c = 2..7}`. -/
theorem naplyw_iff (n a b : Nat) (hn : 10 ≤ n) (ha : 8 ≤ a) (hb : 1 ≤ b) (hL : L a (a + b) = n) :
    ¬ wRodzic a b ↔ ((b = 1 ∧ a = n - 2) ∨ (2 ≤ b ∧ b ≤ 7 ∧ a = n + b - 3)) := by
  rcases Nat.lt_or_ge b 8 with hb7 | hb8
  · -- `b ≤ 7`: OBIE strony prawdziwe
    constructor
    · intro _
      exact a_wyznaczone n a b hn ha hb (by omega) hL
    · intro _
      exact naplyw_maleB n a b hn ha hb (by omega) hL
  · -- `b ≥ 8`: OBIE strony fałszywe
    constructor
    · intro hnw
      exact absurd (duze_b_ma_rodzica a b ha hb8) hnw
    · intro hr
      rcases hr with ⟨he, _⟩ | ⟨_, h7, _⟩
      · omega
      · omega

/-! ## 7.  DOMKNIĘCIE W DRUGĄ STRONĘ — siedem węzłów NAPRAWDĘ leży na poziomie `n` i w `R` -/

/-- Głowa `W(n)`: węzeł `(a,b) = (n−2, 1)`, czyli `(j,k) = (n−2, n−1)`. -/
theorem W_head_level (n : Nat) (hn : 10 ≤ n) : L (n - 2) (n - 1) = n := by
  have h := kappa_row 1 (by omega) (n - 2) (by omega) (by omega)
  have e : n - 2 + 1 = n - 1 := by omega
  rw [e] at h
  simp only [kap] at h
  omega

/-- Ogon `W(n)`: węzeł `(a,b) = (n+c−3, c)` dla `c = 2..7`, czyli `(j,k) = (n+c−3, n+2c−3)`. -/
theorem W_tail_level (n c : Nat) (hn : 10 ≤ n) (h2 : 2 ≤ c) (h7 : c ≤ 7) :
    L (n + c - 3) (n + 2 * c - 3) = n := by
  have h := kappa_row c h7 (n + c - 3) (by omega) (by omega)
  have e : n + c - 3 + c = n + 2 * c - 3 := by omega
  rw [e] at h
  have hc : c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [kap] at h; omega)


/-! ## 8.  KONTROLA PRZYRZĄDU — teza NIE jest prawdziwa o niczym

Bez tego `naplyw_iff` mogłoby mieć przesłanki niespełnialne (`hL` + `hn` + `ha`) i być
prawdziwe pusto.  Poniżej jeden świadek DODATNI (napływ istnieje) i jeden UJEMNY
(`¬ wRodzic` NIE zachodzi zawsze — więc lewa strona coś rozróżnia). -/



end A252864.DYN2

end

section
-- module _DYN2_W0
/-
  A252864 — `_DYN2_W0.lean`.  WIERSZ `j = 0` TWIERDZENIA `[R3]`:  `n₁′ = n₅ + 7`.
  Lean 4, BEZ Mathlib.
  ⛔ ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.

  To jedyny wiersz z NAPŁYWEM — wektor afiniczny `w = (7,0,0,0,0)`.
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-! ## 0.  Lista siedmiu węzłów napływu `W(n)` w koordynatach `(j,k)` -/

/-- `W(n)` jawnie: głowa `(a,b) = (n−2,1)`, ogon `c = 2..7` daje `(n+c−3, n+2c−3)`. -/
def Wlist (n : Nat) : List Node :=
  [(n-2, n-1), (n-1, n+1), (n, n+3), (n+1, n+5), (n+2, n+7), (n+3, n+9), (n+4, n+11)]

theorem Wlist_len (n : Nat) : (Wlist n).length = 7 := rfl

theorem Wlist_nodup (n : Nat) (hn : 10 ≤ n) : (Wlist n).Nodup := by
  simp only [Wlist, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, Prod.mk.injEq, and_true, not_or, not_false_eq_true]
  omega

/-- Każdy węzeł `W(n)` ma `b ≤ 7`, czyli `k < j + 8`. -/
theorem Wlist_small (n : Nat) (hn : 10 ≤ n) (w : Node) (hw : w ∈ Wlist n) : w.2 < w.1 + 8 := by
  simp only [Wlist, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (dsimp only; omega)

/-- Charakteryzacja członkostwa w `W(n)` we współrzędnych `(a,b)`. -/
theorem mem_Wlist (n a b : Nat) (hn : 10 ≤ n) :
    (a, a + b) ∈ Wlist n ↔ ((b = 1 ∧ a = n - 2) ∨ (2 ≤ b ∧ b ≤ 7 ∧ a = n + b - 3)) := by
  simp only [Wlist, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  omega

/-! ## 1.  Mosty klas na `klab` -/

theorem klab_eq0 (a b : Nat) : klab a b = 0 ↔ C0 a b := by
  rw [← klR_klab]; exact klR_eq0 a b

theorem klab_eq4 (a b : Nat) (ha : 1 ≤ a) : klab a b = 4 ↔ ¬ C3 a b := by
  rw [← klR_klab]; exact klR_eq4 a b ha

/-- Klasa 4 ⇒ węzeł NIE leży w `I₁` (łańcuch zagnieżdżeń `C0 → C1 → C2 → C3`). -/
theorem kl4_notC0 (a b : Nat) (ha : 1 ≤ a) (h : klab a b = 4) : ¬ C0 a b := by
  have h3 := (klab_eq4 a b ha).mp h
  intro h0
  exact h3 (nest_23 a b ha (nest_12 a b ha (nest_01 a b ha h0)))

/-! ## 2.  NORMALIZACJA — element listy `vv` w koordynatach `(a,b)` -/

theorem inRk_iff (n : Nat) (k : Fin 5) (z : Node) :
    (z ∈ (run n).2.1 ∧ (8 ≤ z.1 && z.1 < z.2 && klR z == k) = true)
      ↔ ∃ a b, 8 ≤ a ∧ 1 ≤ b ∧ z = (a, a + b) ∧ L a (a + b) = n ∧ klab a b = k := by
  constructor
  · rintro ⟨hz, hp⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨h8, hlt⟩, hcl⟩ := hp
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, 8 ≤ a ∧ 1 ≤ b ∧ z = (a, a + b) := by
      refine ⟨z.1, z.2 - z.1, h8, by omega, ?_⟩
      have : z.1 + (z.2 - z.1) = z.2 := by omega
      rw [this]
    exact ⟨a, b, ha, hb, rfl, ((mem_gen_iff _ _).mp hz).2, by rw [← klR_klab]; exact hcl⟩
  · rintro ⟨a, b, ha, hb, rfl, hL, hcl⟩
    refine ⟨(mem_gen_iff _ _).mpr ⟨by omega, hL⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨ha, by omega⟩, by rw [klR_klab]; exact hcl⟩

/-! ## 3.  Siedem węzłów `W(n)` — poziom `n` i klasa `0` -/

theorem W_head_ok (m : Nat) : L (m + 8) (m + 8 + 1) = m + 10 ∧ klab (m + 8) 1 = 0 := by
  refine ⟨?_, (klab_eq0 _ _).mpr (b1_in_I1 (m + 8) (by omega))⟩
  have h := W_head_level (m + 10) (by omega)
  have e1 : m + 10 - 2 = m + 8 := by omega
  have e2 : m + 10 - 1 = m + 8 + 1 := by omega
  rw [e1, e2] at h
  exact h

theorem W_tail_ok (m c : Nat) (h2 : 2 ≤ c) (h7 : c ≤ 7) :
    L (m + 7 + c) (m + 7 + c + c) = m + 10 ∧ klab (m + 7 + c) c = 0 := by
  refine ⟨?_, (klab_eq0 _ _).mpr (C0_tail m c h2 h7)⟩
  have h := W_tail_level (m + 10) c (by omega) h2 h7
  have e1 : m + 10 + c - 3 = m + 7 + c := by omega
  have e2 : m + 10 + 2 * c - 3 = m + 7 + c + c := by omega
  rw [e1, e2] at h
  exact h

/-! ## 4.  ROZBIÓR `[R3]` DLA `j = 0` — obraz `childB` klasy 4 ⊍ napływ `W(n)` -/

theorem row0_mem (n : Nat) (hn : 10 ≤ n) (z : Node) :
    (z ∈ (run n).2.1 ∧ (8 ≤ z.1 && z.1 < z.2 && klR z == 0) = true)
      ↔ ((∃ q, (q ∈ (run (n-1)).2.1 ∧ (8 ≤ q.1 && q.1 < q.2 && klR q == 4) = true)
              ∧ childB q = z) ∨ z ∈ Wlist n) := by
  rw [inRk_iff]
  constructor
  · rintro ⟨a, b, ha, hb, rfl, hL, hcl⟩
    have hC0 : C0 a b := (klab_eq0 a b).mp hcl
    rcases Nat.lt_or_ge b 8 with hb7 | hb8
    · exact Or.inr ((mem_Wlist n a b hn).mpr (a_wyznaczone n a b hn ha hb (by omega) hL))
    · refine Or.inl ?_
      have hC2 : C2 a b := nest_12 a b (by omega) (nest_01 a b (by omega) hC0)
      have hpar : tparent a (a + b) = (b, a) := (parent_B_iff a b ha (by omega)).mpr hC2
      have hba : b < a := by
        have hw : wRodzic a b := duze_b_ma_rodzica a b ha hb8
        simp only [wRodzic, hpar] at hw
        exact hw.2
      obtain ⟨r, rfl⟩ : ∃ r, a = b + r := ⟨a - b, by omega⟩
      have hr : 1 ≤ r := by omega
      have hlv := tparent_lvl (b + r) (b + r + b) (by omega) (by omega)
      simp only [hpar] at hlv
      have hk4 : klab b r = 4 := by
        have hfin5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
        rcases hfin5 (klab b r) with h|h|h|h|h
        · exfalso
          have hC0br : C0 b r := (klab_eq0 b r).mp h
          have e : b + r + b = 2 * b + r := by omega
          have hpar' : tparent (b + r) (2 * b + r) = (b, b + r) := by rw [← e]; exact hpar
          exact ((R2_B b r (by omega)).mp hpar') hC0br
        · exfalso
          have hx := D3_B_I2 b r (by omega) hr h
          rw [hcl] at hx; exact absurd hx (by decide)
        · exfalso
          have hx := D3_B_I3 b r (by omega) hr h
          rw [hcl] at hx; exact absurd hx (by decide)
        · exfalso
          have hx := D3_B_I4 b r (by omega) hr h
          rw [hcl] at hx; exact absurd hx (by decide)
        · exact h
      refine ⟨(b, b + r), ?_, ?_⟩
      · rw [inRk_iff]
        exact ⟨b, r, by omega, hr, rfl, by omega, hk4⟩
      · simp only [childB, Prod.mk.injEq, and_true, true_and]
        all_goals omega
  · rintro (⟨q, hq, rfl⟩ | hw)
    · rw [inRk_iff] at hq
      obtain ⟨p, r, hp, hr, rfl, hqL, hqcl⟩ := hq
      have hnC0 : ¬ C0 p r := kl4_notC0 p r (by omega) hqcl
      have htc : IsTChild (p, p + r) (p + r, 2 * p + r) := (R2_B p r hp).mpr hnC0
      simp only [IsTChild] at htc
      have hlv := tparent_lvl (p + r) (2 * p + r) (by omega) (by omega)
      simp only [htc] at hlv
      refine ⟨p + r, p, by omega, by omega, ?_, ?_, D3_B_I5 p r hp hr hqcl⟩
      · simp only [childB, Prod.mk.injEq, and_true, true_and]
        all_goals omega
      · have e : p + r + p = 2 * p + r := by omega
        rw [e]; omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 10 := ⟨n - 10, by omega⟩
      simp only [Wlist, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact ⟨m+8, 1, by omega, by omega, by simp only [Prod.mk.injEq, and_true, true_and]; all_goals omega,
          (W_head_ok m).1, (W_head_ok m).2⟩
      · exact ⟨m+7+2, 2, by omega, by omega, by simp only [Prod.mk.injEq, and_true, true_and]; all_goals omega,
          (W_tail_ok m 2 (by omega) (by omega)).1, (W_tail_ok m 2 (by omega) (by omega)).2⟩
      · exact ⟨m+7+3, 3, by omega, by omega, by simp only [Prod.mk.injEq, and_true, true_and]; all_goals omega,
          (W_tail_ok m 3 (by omega) (by omega)).1, (W_tail_ok m 3 (by omega) (by omega)).2⟩
      · exact ⟨m+7+4, 4, by omega, by omega, by simp only [Prod.mk.injEq, and_true, true_and]; all_goals omega,
          (W_tail_ok m 4 (by omega) (by omega)).1, (W_tail_ok m 4 (by omega) (by omega)).2⟩
      · exact ⟨m+7+5, 5, by omega, by omega, by simp only [Prod.mk.injEq, and_true, true_and]; all_goals omega,
          (W_tail_ok m 5 (by omega) (by omega)).1, (W_tail_ok m 5 (by omega) (by omega)).2⟩
      · exact ⟨m+7+6, 6, by omega, by omega, by simp only [Prod.mk.injEq, and_true, true_and]; all_goals omega,
          (W_tail_ok m 6 (by omega) (by omega)).1, (W_tail_ok m 6 (by omega) (by omega)).2⟩
      · exact ⟨m+7+7, 7, by omega, by omega, by simp only [Prod.mk.injEq, and_true, true_and]; all_goals omega,
          (W_tail_ok m 7 (by omega) (by omega)).1, (W_tail_ok m 7 (by omega) (by omega)).2⟩

/-! ## 5.  WIERSZ `j = 0` TWIERDZENIA `[R3]`:  `n₁′ = n₅ + 7` -/

/-- **`thm:dynamics`, wiersz `j = 0`.**  Węzły klasy `I₁` na poziomie `n` to dokładnie
    B-dzieci węzłów klasy `I₅` z poziomu `n−1` ORAZ siedem węzłów NAPŁYWU `W(n)`.
    Siódemka to wektor afiniczny `w = (7,0,0,0,0)`. -/
theorem row0 (n : Nat) (hn : 10 ≤ n) : vv klR n 0 = vv klR (n-1) 4 + 7 := by
  have h : vv klR n 0 = vv klR (n-1) 4 + ([] : List Node).length + (Wlist n).length := by
    unfold vv
    refine LICZ.length_split3' _ _ [] (Wlist n) childB childB
      (LICZ.nodup_filter _ _ (Bfs.gen_nodup n))
      (LICZ.nodup_filter _ _ (Bfs.gen_nodup (n-1)))
      (by simp) (Wlist_nodup n hn) childB_inj childB_inj
      (by intro x y _ hy; simp at hy)
      ?_ (by intro x y hx _; simp at hx) ?_
    · -- ROZŁĄCZNOŚĆ obrazu z napływem: B-dziecko ma `k − j = p ≥ 8`, węzeł `W(n)` ma `≤ 7`
      intro x w hx hw hc
      have hx' := (LICZ.mem_filter_iff _ _ _).mp hx
      rw [inRk_iff] at hx'
      obtain ⟨p, r, hp, hr, rfl, _, _⟩ := hx'
      have hs := Wlist_small n hn w hw
      rw [← hc] at hs
      simp only [childB] at hs
      omega
    · -- ZAWARTOŚĆ list — to jest `row0_mem`
      intro z
      rw [LICZ.mem_filter_iff, row0_mem n hn z]
      constructor
      · rintro (⟨q, hq, rfl⟩ | hw)
        · exact Or.inl ⟨q, (LICZ.mem_filter_iff _ _ _).mpr hq, rfl⟩
        · exact Or.inr (Or.inr hw)
      · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, _⟩ | hw)
        · exact Or.inl ⟨q, (LICZ.mem_filter_iff _ _ _).mp hq, rfl⟩
        · simp at hq
        · exact Or.inr hw
  have e0 : ([] : List Node).length = 0 := rfl
  rw [e0, Wlist_len n] at h
  omega

end A252864.DYN2

end

section
-- module _DYN2_W12
/-
  A252864 — `_DYN2_W12.lean`.  WIERSZE `j = 1` i `j = 2` MACIERZY `M` (`thm:dynamics`,
  MOST.md:397-416).
  ⛔ ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`, ZERO Mathlib.

  TEZY:
    `row1 : vv klR n 1 = vv klR (n-1) 3`                  (`M 1 3 = 1`, `w 1 = 0`)
    `row2 : vv klR n 2 = vv klR (n-1) 1 + vv klR (n-1) 2` (`M 2 1 = M 2 2 = 1`, `w 2 = 0`)

  ODWZOROWANIE: `childB`, nie `childA` (to jest cała różnica wobec `_DYN2_W3` / `_DYN2_W4`).
  `childB (A, A+B) = (A+B, A+(A+B))`, czyli B-rodzicem węzła `(a, a+b)` jest `(b, a)`.
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-! ## 0.  Kształt `childB` w koordynatach `(a,b)` -/

/-- `childB` na węźle zapisanym jako `(u, u+v)`.  `rfl`, bo `childB p = (p.2, p.1 + p.2)`. -/
theorem childB_ab (u v : Nat) : childB (u, u + v) = (u + v, u + (u + v)) := rfl

/-- Każdy element `Fin 5` jest jedną z pięciu wartości — potrzebne do WYCZERPANIA klas. -/
theorem fin5_cases : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by decide

/-! ## 1.  KROK W PRZÓD — wspólny rdzeń wierszy 1 i 2

Węzeł `z = (a, a+b)` z `¬C0` i `C2` (czyli klasy 1 albo 2) na poziomie `n ≥ 10`:
① rodzicem-drzewowym jest B-rodzic `(b, a)`  ② `b ≥ 8`  ③ `b < a`  ④ poziom `n−1`
⑤ B-rodzic NIE jest klasy 0 (bo `z` jest jego dzieckiem drzewowym — `R2_B`). -/

theorem B_pack (n a b : Nat) (hn : 10 ≤ n) (ha : 8 ≤ a) (hb : 1 ≤ b)
    (hL : L a (a + b) = n) (hn0 : ¬ C0 a b) (hC2 : C2 a b) :
    ∃ B, a = b + B ∧ 8 ≤ b ∧ 1 ≤ B ∧ L b (b + B) = n - 1 ∧ ¬ C0 b B
         ∧ tparent a (a + b) = (b, a) := by
  -- ① `b ≥ 2`: przy `b = 1` węzeł leżałby w `I₁` (`b1_in_I1`), a mamy `¬C0`
  have hb2 : 2 ≤ b := by
    rcases Nat.lt_or_ge b 2 with h | h
    · exfalso
      have hb1 : b = 1 := by omega
      subst hb1
      exact hn0 (b1_in_I1 a ha)
    · exact h
  -- ① rodzicem-drzewowym jest B-rodzic
  have htp : tparent a (a + b) = (b, a) := (parent_B_iff a b ha hb2).mpr hC2
  have hfst : (tparent a (a + b)).1 = b := by rw [htp]
  have hsnd : (tparent a (a + b)).2 = a := by rw [htp]
  -- ② `b ≥ 8` — inaczej B-rodzic wypada z `R`, więc `z` byłby NAPŁYWEM, a napływ leży w `I₁`
  have hb8 : 8 ≤ b := by
    rcases Nat.lt_or_ge b 8 with h | h
    · exfalso
      have hnw : ¬ wRodzic a b := by
        intro hw
        have h1 := hw.1
        rw [hfst] at h1
        omega
      rcases (naplyw_iff n a b hn ha hb hL).mp hnw with ⟨he, _⟩ | ⟨_, h7, hae⟩
      · omega
      · have hC0 := C0_tail (n - 10) b (by omega) (by omega)
        have e : n - 10 + 7 + b = a := by omega
        rw [e] at hC0
        exact hn0 hC0
    · exact h
  -- ③ `b < a`:  gdyby `a ≤ b`, to `(3a+1)² ≤ (a+2b+1)² < 5(a+1)²` ⇒ `4a² < 4a+4` ⇒ `a ≤ 1`
  have hba : b < a := by
    rcases Nat.lt_or_ge b a with h | h
    · exact h
    · exfalso
      have hm : (3*a + 1) * (3*a + 1) ≤ (a + 2*b + 1) * (a + 2*b + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      have ea : (3*a + 1) * (3*a + 1) = 9 * (a*a) + 6*a + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        rw [KW.c33 a]
        omega
      have eb : (a + 1) * (a + 1) = a*a + 2*a + 1 := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
        omega
      have h8 : 8 * a ≤ a * a := Nat.mul_le_mul_right a ha
      simp only [C2] at hC2
      omega
  -- ④ poziom rodzica = `n − 1`
  have hlvl : L b a + 1 = L a (a + b) := by
    have hh := tparent_lvl a (a + b) (by omega) (by omega)
    rw [hfst, hsnd] at hh
    exact hh
  have eab : b + (a - b) = a := by omega
  refine ⟨a - b, by omega, hb8, by omega, ?_, ?_, htp⟩
  · rw [eab]; omega
  · -- ⑤ `z` JEST dzieckiem drzewowym B-rodzica, więc B-rodzic nie leży w `I₁` (`R2_B`)
    have e2 : 2*b + (a - b) = a + b := by omega
    have hIsT : IsTChild (b, b + (a - b)) (b + (a - b), 2*b + (a - b)) := by
      show tparent (b + (a - b)) (2*b + (a - b)) = (b, b + (a - b))
      rw [eab, e2]
      exact htp
    exact (R2_B b (a - b) hb8).mp hIsT

/-! ## 2.  KROK WSTECZ — poziom B-dziecka

`q = (A, A+B)` z `¬C0` ma B-dziecko DRZEWOWE (`R2_B`), więc leży ono poziom wyżej. -/

theorem B_back_level (n A B : Nat) (hn : 10 ≤ n) (hA : 8 ≤ A) (hB : 1 ≤ B)
    (hL : L A (A + B) = n - 1) (hn0 : ¬ C0 A B) :
    L (A + B) (A + (A + B)) = n := by
  have hIsT : IsTChild (A, A + B) (A + B, 2*A + B) := (R2_B A B hA).mpr hn0
  have htp : tparent (A + B) (2*A + B) = (A, A + B) := hIsT
  have hf : (tparent (A + B) (2*A + B)).1 = A := by rw [htp]
  have hs : (tparent (A + B) (2*A + B)).2 = A + B := by rw [htp]
  have hh := tparent_lvl (A + B) (2*A + B) (by omega) (by omega)
  rw [hf, hs] at hh
  have e : 2*A + B = A + (A + B) := by omega
  rw [e] at hh
  omega

/-! ## 3.  WIERSZ `j = 1` NA POZIOMIE CZŁONKOSTWA:  `I₂(n) = B(I₄(n−1))` -/

theorem row1_mem (n : Nat) (hn : 10 ≤ n) (z : Node) :
    (z ∈ (run n).2.1 ∧ (8 ≤ z.1 && z.1 < z.2 && klR z == 1) = true)
      ↔ ∃ q, (q ∈ (run (n-1)).2.1 ∧ (8 ≤ q.1 && q.1 < q.2 && klR q == 3) = true)
             ∧ childB q = z := by
  constructor
  · -- W PRZÓD: `z` klasy 2 (`I₂`) ⇒ jego B-rodzic ma klasę 3 (`I₄`) na poziomie `n−1`
    rintro ⟨hz, hp⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨h8, hlt⟩, hcl⟩ := hp
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, 8 ≤ a ∧ 1 ≤ b ∧ z = (a, a + b) := by
      refine ⟨z.1, z.2 - z.1, by omega, by omega, ?_⟩
      have : z.1 + (z.2 - z.1) = z.2 := by omega
      rw [this]
    have hL : L a (a + b) = n := ((mem_gen_iff _ _).mp hz).2
    have hcl1 := (klR_eq1 a b).mp hcl
    have hC2 : C2 a b := (class_le2_iff a b (by omega)).mp (Or.inr (Or.inl hcl))
    obtain ⟨B, rfl, hb8, hB1, hqL, hqn0, htp⟩ := B_pack n a b hn ha hb hL hcl1.1 hC2
    -- KLASA RODZICA PRZEZ WYCZERPANIE: 0 pada na `R2_B`, 1/2/4 dają złą klasę dziecka
    have hqcl : klab b B = 3 := by
      rcases fin5_cases (klab b B) with h | h | h | h | h
      · exact absurd ((klR_eq0 b B).mp (by rw [klR_klab]; exact h)) hqn0
      · exfalso
        have hd := D3_B_I2 b B hb8 hB1 h
        rw [← klR_klab, hcl] at hd
        exact absurd hd (by decide)
      · exfalso
        have hd := D3_B_I3 b B hb8 hB1 h
        rw [← klR_klab, hcl] at hd
        exact absurd hd (by decide)
      · exact h
      · exfalso
        have hd := D3_B_I5 b B hb8 hB1 h
        rw [← klR_klab, hcl] at hd
        exact absurd hd (by decide)
    refine ⟨(b, b + B), ⟨?_, ?_⟩, ?_⟩
    · exact (mem_gen_iff _ _).mpr ⟨by omega, hqL⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨hb8, by omega⟩, ?_⟩
      rw [klR_klab]
      exact hqcl
    · rw [childB_ab]
      have e : b + (b + B) = b + B + b := by omega
      rw [e]
  · -- WSTECZ: rodzic klasy 3 (`I₄`) ⇒ jego B-dziecko ma klasę 1 (`I₂`) na poziomie `n`
    rintro ⟨q, ⟨hq, hqp⟩, rfl⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqp
    obtain ⟨⟨h8, hlt⟩, hcl⟩ := hqp
    obtain ⟨A, B, hA, hB, rfl⟩ : ∃ A B, 8 ≤ A ∧ 1 ≤ B ∧ q = (A, A + B) := by
      refine ⟨q.1, q.2 - q.1, by omega, by omega, ?_⟩
      have : q.1 + (q.2 - q.1) = q.2 := by omega
      rw [this]
    have hqL : L A (A + B) = n - 1 := ((mem_gen_iff _ _).mp hq).2
    have hqn0 : ¬ C0 A B := ((klR_eq3 A B).mp hcl).1
    have hzL : L (A + B) (A + (A + B)) = n := B_back_level n A B hn hA hB hqL hqn0
    have hclab : klab A B = 3 := by rw [← klR_klab]; exact hcl
    have hzc : klab (A + B) A = 1 := D3_B_I4 A B hA hB hclab
    rw [childB_ab]
    refine ⟨(mem_gen_iff _ _).mpr ⟨by omega, hzL⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have e : A + (A + B) = A + B + A := by omega
    rw [e, klR_klab]
    exact hzc

/-! ## 4.  WIERSZ `j = 2` NA POZIOMIE CZŁONKOSTWA:  `I₃(n) = B(I₂(n−1)) ⊍ B(I₃(n−1))` -/

theorem row2_mem (n : Nat) (hn : 10 ≤ n) (z : Node) :
    (z ∈ (run n).2.1 ∧ (8 ≤ z.1 && z.1 < z.2 && klR z == 2) = true)
      ↔ (∃ q, (q ∈ (run (n-1)).2.1 ∧ (8 ≤ q.1 && q.1 < q.2 && klR q == 1) = true)
              ∧ childB q = z)
        ∨ (∃ q, (q ∈ (run (n-1)).2.1 ∧ (8 ≤ q.1 && q.1 < q.2 && klR q == 2) = true)
                ∧ childB q = z) := by
  constructor
  · rintro ⟨hz, hp⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨h8, hlt⟩, hcl⟩ := hp
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, 8 ≤ a ∧ 1 ≤ b ∧ z = (a, a + b) := by
      refine ⟨z.1, z.2 - z.1, by omega, by omega, ?_⟩
      have : z.1 + (z.2 - z.1) = z.2 := by omega
      rw [this]
    have hL : L a (a + b) = n := ((mem_gen_iff _ _).mp hz).2
    have hcl2 := (klR_eq2 a b).mp hcl
    obtain ⟨B, rfl, hb8, hB1, hqL, hqn0, htp⟩ :=
      B_pack n a b hn ha hb hL hcl2.1 hcl2.2.2
    -- KLASA RODZICA ∈ {1,2}: 0 pada na `R2_B`, 3 dałoby dziecko klasy 1, 4 — klasy 0
    have hqcl : klab b B = 1 ∨ klab b B = 2 := by
      rcases fin5_cases (klab b B) with h | h | h | h | h
      · exact absurd ((klR_eq0 b B).mp (by rw [klR_klab]; exact h)) hqn0
      · exact Or.inl h
      · exact Or.inr h
      · exfalso
        have hd := D3_B_I4 b B hb8 hB1 h
        rw [← klR_klab, hcl] at hd
        exact absurd hd (by decide)
      · exfalso
        have hd := D3_B_I5 b B hb8 hB1 h
        rw [← klR_klab, hcl] at hd
        exact absurd hd (by decide)
    have hmem : (b, b + B) ∈ (run (n-1)).2.1 := (mem_gen_iff _ _).mpr ⟨by omega, hqL⟩
    have hchild : childB (b, b + B) = (b + B, b + B + b) := by
      rw [childB_ab]
      have e : b + (b + B) = b + B + b := by omega
      rw [e]
    rcases hqcl with h | h
    · left
      refine ⟨(b, b + B), ⟨hmem, ?_⟩, hchild⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨hb8, by omega⟩, ?_⟩
      rw [klR_klab]; exact h
    · right
      refine ⟨(b, b + B), ⟨hmem, ?_⟩, hchild⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      refine ⟨⟨hb8, by omega⟩, ?_⟩
      rw [klR_klab]; exact h
  · -- WSTECZ: oba źródła dają `¬C0` i klasę dziecka 2 (`D3_B_I2` / `D3_B_I3`)
    intro hor
    have hcore : ∃ A B, 8 ≤ A ∧ 1 ≤ B ∧ ¬ C0 A B ∧ klab (A + B) A = 2
                   ∧ L A (A + B) = n - 1 ∧ childB (A, A + B) = z := by
      rcases hor with ⟨q, ⟨hq, hqp⟩, hqz⟩ | ⟨q, ⟨hq, hqp⟩, hqz⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqp
        obtain ⟨⟨h8, hlt⟩, hcl⟩ := hqp
        obtain ⟨A, B, hA, hB, rfl⟩ : ∃ A B, 8 ≤ A ∧ 1 ≤ B ∧ q = (A, A + B) := by
          refine ⟨q.1, q.2 - q.1, by omega, by omega, ?_⟩
          have : q.1 + (q.2 - q.1) = q.2 := by omega
          rw [this]
        have hqL : L A (A + B) = n - 1 := ((mem_gen_iff _ _).mp hq).2
        have hclab : klab A B = 1 := by rw [← klR_klab]; exact hcl
        exact ⟨A, B, hA, hB, ((klR_eq1 A B).mp hcl).1,
               D3_B_I2 A B hA hB hclab, hqL, hqz⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqp
        obtain ⟨⟨h8, hlt⟩, hcl⟩ := hqp
        obtain ⟨A, B, hA, hB, rfl⟩ : ∃ A B, 8 ≤ A ∧ 1 ≤ B ∧ q = (A, A + B) := by
          refine ⟨q.1, q.2 - q.1, by omega, by omega, ?_⟩
          have : q.1 + (q.2 - q.1) = q.2 := by omega
          rw [this]
        have hqL : L A (A + B) = n - 1 := ((mem_gen_iff _ _).mp hq).2
        have hclab : klab A B = 2 := by rw [← klR_klab]; exact hcl
        exact ⟨A, B, hA, hB, ((klR_eq2 A B).mp hcl).1,
               D3_B_I3 A B hA hB hclab, hqL, hqz⟩
    obtain ⟨A, B, hA, hB, hqn0, hzc, hqL, hqz⟩ := hcore
    rw [childB_ab] at hqz
    subst hqz
    have hzL : L (A + B) (A + (A + B)) = n := B_back_level n A B hn hA hB hqL hqn0
    refine ⟨(mem_gen_iff _ _).mpr ⟨by omega, hzL⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have e : A + (A + B) = A + B + A := by omega
    rw [e, klR_klab]
    exact hzc

/-! ## 5.  DWIE TEZY GŁÓWNE — wiersze `j = 1` i `j = 2` twierdzenia `[R3]` -/

/-- **WIERSZ `j = 1`:** `n₂′ = n₄`  (`M 1 3 = 1`, `w 1 = 0`). -/
theorem row1 (n : Nat) (hn : 10 ≤ n) : vv klR n 1 = vv klR (n-1) 3 := by
  unfold vv
  refine LICZ.length_split1 _ _ childB
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup n))
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup (n-1))) childB_inj ?_
  intro z
  rw [LICZ.mem_filter_iff]
  rw [row1_mem n hn z]
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, (LICZ.mem_filter_iff _ _ _).mpr hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, (LICZ.mem_filter_iff _ _ _).mp hq, rfl⟩

/-- **WIERSZ `j = 2`:** `n₃′ = n₂ + n₃`  (`M 2 1 = M 2 2 = 1`, `w 2 = 0`).
    Dwa źródła z TĄ SAMĄ funkcją `childB` ⇒ `length_split2'` (wersja z primem). -/
theorem row2 (n : Nat) (hn : 10 ≤ n) : vv klR n 2 = vv klR (n-1) 1 + vv klR (n-1) 2 := by
  unfold vv
  refine LICZ.length_split2' _ _ _ childB childB
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup n))
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup (n-1)))
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup (n-1)))
    childB_inj childB_inj ?_ ?_
  · -- ROZŁĄCZNOŚĆ OBRAZÓW: `childB` injektywne, a węzeł nie ma naraz klasy 1 i 2
    intro x y hx hy hxy
    have hx1 : klR x = 1 := by
      have := (LICZ.mem_filter_iff _ _ _).mp hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this.2.2
    have hy2 : klR y = 2 := by
      have := (LICZ.mem_filter_iff _ _ _).mp hy
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this.2.2
    have hxyeq : x = y := childB_inj x y hxy
    rw [hxyeq, hy2] at hx1
    exact absurd hx1 (by decide)
  · intro z
    rw [LICZ.mem_filter_iff, row2_mem n hn z]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨q, (LICZ.mem_filter_iff _ _ _).mpr hq, rfl⟩
      · exact Or.inr ⟨q, (LICZ.mem_filter_iff _ _ _).mpr hq, rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨q, (LICZ.mem_filter_iff _ _ _).mp hq, rfl⟩
      · exact Or.inr ⟨q, (LICZ.mem_filter_iff _ _ _).mp hq, rfl⟩

end A252864.DYN2

end

section
-- module _DYN2_W4
/-
  A252864 — `_DYN2_W4.lean`.  WIERSZ `j = 4` MACIERZY `M` (`thm:dynamics`, MOST.md:397-416).
  ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`, ZERO Mathlib.

  TEZA:  `vv klR n 4 = vv klR (n-1) 3 + vv klR (n-1) 4`   (czyli `M 4 3 = M 4 4 = 1`, `w 4 = 0`)
  Klasa `I₅` na poziomie `n` = A-obrazy klas `I₄` i `I₅` z poziomu `n−1`.
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq A252864.ALemat A252864.MostL A252864.DYN

/-! ## 0.  Brakujące ogniwa zagnieżdżenia progów: `C1 → C2 → C3` -/

/-- `I₂ ⊂ I₃`: `(x+1)² ≤ (x+3)²`, więc `C1 → C2`. -/
theorem nest12 (a b : Nat) : C1 a b → C2 a b := by
  intro h
  simp only [C1] at h
  simp only [C2]
  have hmono : (a+2*b+1)*(a+2*b+1) ≤ (a+2*b+3)*(a+2*b+3) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `I₃ ⊂ I₄`: rozwinięcie `(x+1)² = x² + 2x + 1` sprowadza to do arytmetyki liniowej. -/
theorem nest23 (a b : Nat) : C2 a b → C3 a b := by
  intro h
  simp only [C2] at h
  simp only [C3]
  have eex : (a+2*b+1)*(a+2*b+1) = (a+2*b)*(a+2*b) + 2*(a+2*b) + 1 := by
    simp only [Nat.add_mul, Nat.mul_add]; omega
  omega

/-! ## 1.  Klasa 4 jako koniunkcja warunków (analogicznie do `klR_eq2` / `klR_eq3`) -/

theorem klR_eq4_full (a b : Nat) :
    klR (a, a+b) = 4 ↔ (¬ C0 a b ∧ ¬ C1 a b ∧ ¬ C2 a b ∧ ¬ C3 a b) := by
  rw [klR_val]; by_cases h0 : C0 a b
  · simp [h0]
  · by_cases h1 : C1 a b
    · simp [h0, h1]
    · by_cases h2 : C2 a b
      · simp [h0, h1, h2]
      · by_cases h3 : C3 a b
        · simp [h0, h1, h2, h3]
        · simp [h0, h1, h2, h3]

/-- Postać normalna klasy 4: samo `¬ C3` wystarcza (przy `a ≥ 1`), bo `C0 → C1 → C2 → C3`. -/
theorem klR_eq4_neg (a b : Nat) (ha : 1 ≤ a) : klR (a, a+b) = 4 ↔ ¬ C3 a b := by
  rw [klR_eq4_full]
  constructor
  · rintro ⟨_, _, _, h⟩; exact h
  · intro h3
    have h2 : ¬ C2 a b := fun hh => h3 (nest23 a b hh)
    have h1 : ¬ C1 a b := fun hh => h2 (nest12 a b hh)
    have h0 : ¬ C0 a b := fun hh => h1 (nest01 a b ha hh)
    exact ⟨h0, h1, h2, h3⟩

/-! ## 2.  WIERSZ `j = 4` na poziomie CZŁONKOSTWA — dwa źródła, jedno odwzorowanie `childA` -/

theorem row4_mem (n : Nat) (hn : 1 ≤ n) (z : Node) :
    (z ∈ (run n).2.1 ∧ (8 ≤ z.1 && z.1 < z.2 && klR z == 4) = true)
      ↔ (∃ q, (q ∈ (run (n-1)).2.1 ∧ (8 ≤ q.1 && q.1 < q.2 && klR q == 3) = true)
              ∧ childA q = z)
        ∨ (∃ q, (q ∈ (run (n-1)).2.1 ∧ (8 ≤ q.1 && q.1 < q.2 && klR q == 4) = true)
                ∧ childA q = z) := by
  constructor
  · -- KROK W PRZÓD: `z` klasy 4 ⇒ jego A-rodzic ma klasę 3 albo 4 i leży na poziomie `n−1`.
    rintro ⟨hz, hp⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
    obtain ⟨⟨h8, hlt⟩, hcl⟩ := hp
    obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, 8 ≤ a ∧ 1 ≤ b ∧ z = (a, a + b) := by
      refine ⟨z.1, z.2 - z.1, by omega, by omega, ?_⟩
      have : z.1 + (z.2 - z.1) = z.2 := by omega
      rw [this]
    have hL : L a (a + b) = n := ((mem_gen_iff _ _).mp hz).2
    rw [klR_eq4_full] at hcl
    obtain ⟨hn0, hn1, hn2, hn3⟩ := hcl
    -- `b = 1` dałoby `C0` (`b1_in_I1`) — sprzeczność z `¬ C0`
    have hb2 : 2 ≤ b := by
      rcases Nat.lt_or_ge b 2 with h | h
      · exfalso; have hb1 : b = 1 := by omega
        subst hb1; exact hn0 (b1_in_I1 a ha)
      · exact h
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hc1 : 1 ≤ c := by omega
    -- TOŻSAMOŚĆ `C3 a (c+1) ≡ C2 a c` (podstawienie `x ↦ x+2` przy stałym `a`)
    have en0 : a + 2*(c+1) = a + 2*c + 2 := by omega
    have eex : (a+2*c+2)*(a+2*c+2) = (a+2*c+1)*(a+2*c+1) + 2*(a+2*c+1) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hqn2 : ¬ C2 a c := by
      intro hh
      apply hn3
      simp only [C3, en0]
      simp only [C2] at hh
      omega
    have hqn1 : ¬ C1 a c := fun hh => hqn2 (nest12 a c hh)
    have hqn0 : ¬ C0 a c := fun hh => hqn1 (nest01 a c (by omega) hh)
    -- POZIOM RODZICA = `n−1`, przez A-LEMAT (ostrość z `nosq5`)
    have hstrict : (a + 2*c + 3)^2 > 5*(a+1)^2 := by
      have e1 : (a + 2*c + 3)^2 = (a + 2*c + 3) * (a + 2*c + 3) := KW.sqp _
      have e2 : 5*(a+1)^2 = 5*((a+1)*(a+1)) := by rw [KW.sqp]
      have hne := nosq5 (a + 2*c + 3) (a+1) (by omega)
      simp only [C1] at hqn1
      omega
    have hstep := (A_lemat a c ha hc1).mpr hstrict
    have enorm : a + (c+1) = a + c + 1 := by omega
    rw [enorm] at hL
    have hqL : L a (a + c) = n - 1 := by omega
    have hqmem : (a, a + c) ∈ (run (n-1)).2.1 := (mem_gen_iff _ _).mpr ⟨by omega, hqL⟩
    have hchild : childA (a, a + c) = (a, a + (c+1)) := by simp [childA, Nat.add_assoc]
    -- ROZBIÓR PO `C3 a c`: zachodzi ⇒ rodzic klasy 3; nie zachodzi ⇒ rodzic klasy 4
    by_cases h3c : C3 a c
    · left
      refine ⟨(a, a + c), ⟨hqmem, ?_⟩, hchild⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨ha, by omega⟩, (klR_eq3 a c).mpr ⟨hqn0, hqn1, hqn2, h3c⟩⟩
    · right
      refine ⟨(a, a + c), ⟨hqmem, ?_⟩, hchild⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨⟨ha, by omega⟩, (klR_eq4_full a c).mpr ⟨hqn0, hqn1, hqn2, h3c⟩⟩
  · -- KROK WSTECZ: rodzic klasy 3 albo 4 ⇒ jego A-dziecko ma klasę 4 na poziomie `n`.
    -- Oba przypadki dają TĘ SAMĄ przesłankę `¬ C2 a c`, więc rozbiór schodzi od razu.
    intro hor
    have hcore : ∃ a c, 8 ≤ a ∧ 1 ≤ c ∧ ¬ C1 a c ∧ ¬ C2 a c
                   ∧ L a (a + c) = n - 1 ∧ childA (a, a + c) = z := by
      rcases hor with ⟨q, ⟨hq, hqp⟩, hqz⟩ | ⟨q, ⟨hq, hqp⟩, hqz⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqp
        obtain ⟨⟨h8, hlt⟩, hcl⟩ := hqp
        obtain ⟨a, c, ha, hc1, rfl⟩ : ∃ a c, 8 ≤ a ∧ 1 ≤ c ∧ q = (a, a + c) := by
          refine ⟨q.1, q.2 - q.1, by omega, by omega, ?_⟩
          have : q.1 + (q.2 - q.1) = q.2 := by omega
          rw [this]
        have hqL : L a (a + c) = n - 1 := ((mem_gen_iff _ _).mp hq).2
        rw [klR_eq3] at hcl
        exact ⟨a, c, ha, hc1, hcl.2.1, hcl.2.2.1, hqL, hqz⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hqp
        obtain ⟨⟨h8, hlt⟩, hcl⟩ := hqp
        obtain ⟨a, c, ha, hc1, rfl⟩ : ∃ a c, 8 ≤ a ∧ 1 ≤ c ∧ q = (a, a + c) := by
          refine ⟨q.1, q.2 - q.1, by omega, by omega, ?_⟩
          have : q.1 + (q.2 - q.1) = q.2 := by omega
          rw [this]
        have hqL : L a (a + c) = n - 1 := ((mem_gen_iff _ _).mp hq).2
        rw [klR_eq4_full] at hcl
        exact ⟨a, c, ha, hc1, hcl.2.1, hcl.2.2.1, hqL, hqz⟩
    obtain ⟨a, c, ha, hc1, hqn1, hqn2, hqL, hqz⟩ := hcore
    have hchild : childA (a, a + c) = (a, a + (c+1)) := by simp [childA, Nat.add_assoc]
    rw [hchild] at hqz
    subst hqz
    -- poziom dziecka = `n`
    have hstrict : (a + 2*c + 3)^2 > 5*(a+1)^2 := by
      have e1 : (a + 2*c + 3)^2 = (a + 2*c + 3) * (a + 2*c + 3) := KW.sqp _
      have e2 : 5*(a+1)^2 = 5*((a+1)*(a+1)) := by rw [KW.sqp]
      have hne := nosq5 (a + 2*c + 3) (a+1) (by omega)
      simp only [C1] at hqn1
      omega
    have hstep := (A_lemat a c ha hc1).mpr hstrict
    have hzL : L a (a + (c+1)) = n := by
      have e : a + (c+1) = a + c + 1 := by omega
      rw [e]; omega
    -- klasa dziecka = 4, przez tożsamość `C3 a (c+1) ≡ C2 a c`
    have en0 : a + 2*(c+1) = a + 2*c + 2 := by omega
    have eex : (a+2*c+2)*(a+2*c+2) = (a+2*c+1)*(a+2*c+1) + 2*(a+2*c+1) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    have hzn3 : ¬ C3 a (c+1) := by
      intro hh
      apply hqn2
      simp only [C3, en0] at hh
      simp only [C2]
      omega
    refine ⟨(mem_gen_iff _ _).mpr ⟨by omega, hzL⟩, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact ⟨⟨ha, by omega⟩, (klR_eq4_neg a (c+1) (by omega)).mpr hzn3⟩

/-! ## 3.  WIERSZ `j = 4` JAKO RÓWNOŚĆ DŁUGOŚCI — `[R3]`, `M 4 3 = M 4 4 = 1`, `w 4 = 0` -/

/-- **WIERSZ `j = 4` TWIERDZENIA `[R3]`:** `n₅′ = n₄ + n₅`. -/
theorem row4 (n : Nat) (hn : 1 ≤ n) :
    vv klR n 4 = vv klR (n-1) 3 + vv klR (n-1) 4 := by
  unfold vv
  refine LICZ.length_split2' _ _ _ childA childA
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup n))
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup (n-1)))
    (LICZ.nodup_filter _ _ (Bfs.gen_nodup (n-1)))
    childA_inj childA_inj ?_ ?_
  · -- ROZŁĄCZNOŚĆ OBRAZÓW: `childA` injektywne, a jeden węzeł nie ma naraz klasy 3 i 4.
    intro x y hx hy hxy
    have hx3 : klR x = 3 := by
      have := (LICZ.mem_filter_iff _ _ _).mp hx
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this.2.2
    have hy4 : klR y = 4 := by
      have := (LICZ.mem_filter_iff _ _ _).mp hy
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this.2.2
    have hxyeq : x = y := childA_inj x y hxy
    rw [hxyeq, hy4] at hx3
    exact absurd hx3 (by decide)
  · intro z
    rw [LICZ.mem_filter_iff, row4_mem n hn z]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨q, (LICZ.mem_filter_iff _ _ _).mpr hq, rfl⟩
      · exact Or.inr ⟨q, (LICZ.mem_filter_iff _ _ _).mpr hq, rfl⟩
    · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨q, (LICZ.mem_filter_iff _ _ _).mp hq, rfl⟩
      · exact Or.inr ⟨q, (LICZ.mem_filter_iff _ _ _).mp hq, rfl⟩

end A252864.DYN2

end

section
-- module _DYN2_Dyn
/-
  A252864 — `_DYN2_Dyn.lean`.  ZŁOŻENIE: `thm:dynamics` = `[R3]` (`MOST.md:397-416`).
  ZERO `native_decide`, ZERO `sorry`, ZERO `axiom`.

  Pięć wierszy macierzy `M`, każdy jako osobna równość długości list:
    j=0  n₁′ = n₅ + 7   (childB z klasy I₅  +  NAPŁYW W(n), 7 węzłów)   `_DYN2_W0`
    j=1  n₂′ = n₄       (childB z klasy I₄)                             `_DYN2_W12`
    j=2  n₃′ = n₂ + n₃  (childB z klas I₂, I₃)                          `_DYN2_W12`
    j=3  n₄′ = n₃       (childA z klasy I₃)                             `_DYN2_W3`
    j=4  n₅′ = n₄ + n₅  (childA z klas I₄, I₅)                          `_DYN2_W4`
-/

namespace A252864.DYN2

open A252864.Tree A252864.Seq


end A252864.DYN2

end

section
-- module Sequence
/- Sequence.lean — DRUGA POŁOWA po rozcięciu (demonstracja agenta ALEMAT, /tmp).
   Pierwsza połowa (defs + run_spec + invariant_j_le_k) = SeqBase.lean. -/

namespace A252864.Seq

open A252864.Tree

/-! ## 3.  Lemat pomostowy — jedyny lemat, który komentarz OEIS podaje w całości

`ℓ(a,b) = min { deg d + Σ dᵢ }` po reprezentacjach `Σ dᵢ φ^i = a·φ + b`, `dᵢ ∈ ℕ`.

Zapis bez liczb niewymiernych: `φ^i = F i · φ + F(i-1)`, więc warunek to PARA równań
na liczbach całkowitych.  To pokazuje, że lemat NIE POTRZEBUJE √5 w ogóle. -/





/-! ### 🔧 MASZYNERIA DO LEMATU POMOSTOWEGO — przeniesiona z `T2dev.lean` (24.08.2026)

`T1.Repr`/`T1.cost`/`T1.F`/`T1.Fm1` w `T2dev.lean` są ZNAK W ZNAK identyczne z powyższymi.
Różnica jest gdzie indziej i jest fatalna — patrz `bridge_as_stated_is_false` na końcu sekcji. -/



/-! #### sumy -/







/-! #### stopień -/







/-! #### Słowa nad {A,B} i dwa układy współrzędnych

`stepAB` działa w układzie `(a,b)`, `stepJK` = `childA`/`childB` w układzie `(j,k)`;
`fromAB (a,b) = (a, a+b)` jest izomorfizmem między nimi.  **To jest miejsce, w którym
teza `bridge` MIAŁA błąd (do 24.08.2026): przykładała `Repr` do `(j,k)` zamiast do `(a,b)`.
Zdanie w tamtej postaci jest fałszywe — obalone przez `bridge_as_stated_is_false`.** -/














/-! #### słowo z cyfr -/





/-! #### (P) reprezentacja → słowo tej samej długości -/


/-! #### (Q) słowo → reprezentacja o koszcie ≤ długość -/







/-! #### montaż -/




/-! ### 🔴🔴 OBALENIE TEZY, KTÓRA STOI NIŻEJ PRZY `sorry` #2

`bridge` przykłada `Repr` do węzła `p = (j,k)`, czyli żąda `Σ dᵢ·Fm1 i = k`.
Prawdziwe równanie brzmi `Σ dᵢ·Fm1 i = k − j` (patrz `bridge_ab`).
Świadek, na którym te dwie tezy się rozjeżdżają: **`p = (1,0)`**.
Para `(1,0)` ma reprezentację `d₁ = 1` o koszcie 2 (i to jest MINIMUM),
a w drzewie **NIE WYSTĘPUJE NIGDY** (`oeis_claim_is_false`).
⇒ kierunek „⟸" tezy `bridge` daje `ReachableBy (1,0) 2` — sprzeczność. -/








/-! ## 4.  A-LEMAT — ogniwo, którego komentarz OEIS W OGÓLE NIE ZAWIERA

Komentarz przechodzi od lematu pomostowego do „the nodes split into five classes"
słowami „From the lemma".  Między nimi leży to: -/




/-! ## 5.  Pięć klas i układ przejść

Note on the OEIS entry: it speaks of "five classes closed under A and B".
Read literally as `∀ p ∈ Iⱼ, childA p ∈ Iⱼ ∧ childB p ∈ Iⱼ`, this fails
(measured: `childA` maps `I₁` into `I₁ ∪ I₂ ∪ I₃`, `childB` into `I₄ ∪ I₅`).
The intended reading concerns the tree children, not the images of
`childA`/`childB`.

🔴🔴 STAŁO TU: „Funkcji klasyfikującej NIE definiuję — bo nie umiem podać jej progów
w sposób, którego bym nie zmyślił.  Zamiast tego jest PARAMETREM".  **To było ZŁE
rozwiązanie i dało FAŁSZYWE twierdzenie** (patrz `dynamics_forall_klasa_is_false` niżej):
parametr kwantyfikowany uniwersalnie znaczy „dla KAŻDEJ funkcji klasyfikującej", a nie
„dla tej właściwej".  Progów nie trzeba było zgadywać — stoją w `MOST.md:349-352`
([R1]) i są zapisywalne CAŁKOWICIE.  `klasaR1` niżej.  `klasa` zostaje jako `variable`
tylko dlatego, że `Transfer.lean` opiera się na niej jako na parametrze. -/

variable (klasa : Node → Fin 5)

/-- Liczność klasy `j` na poziomie `n`, w regionie `R`. -/
def v (n : Nat) (j : Fin 5) : Nat :=
  ((run n).2.1.filter (fun p => 8 ≤ p.1 && p.1 < p.2 && klasa p == j)).length

/-- Macierz przejść M z [R1]. -/
def M : Fin 5 → Fin 5 → Nat
  | 0, 4 => 1
  | 1, 3 => 1
  | 2, 1 => 1
  | 2, 2 => 1
  | 3, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 1
  | _, _ => 0

/-- 🔴 ZNALEZISKO NAJWAŻNIEJSZE Z CAŁEGO PLIKU:
    UKŁAD JEST **AFINICZNY**, nie liniowy.  Stały napływ `w = (7,0,0,0,0)`
    NIE MOŻE zniknąć z zapisu — a w komentarzu OEIS go nie ma.
    Zdanie „the resulting transfer system has characteristic polynomial …"
    opisuje tylko `M`; układ z niezerowym `w` NIE MA wielomianu charakterystycznego. -/
def w : Fin 5 → Nat
  | 0 => 7
  | _ => 0

/-! ### Napływ afiniczny `w` — ZMIERZONY, nie przepisany z prozy

Węzeł „wpływa" do `R` w pokoleniu `n`, gdy sam leży w `R`, a żaden jego możliwy
rodzic z pokolenia `n-1` w `R` nie leży.  Kandydaci na rodzica są obliczalne:
`childA q = p` daje `q = (p₁, p₂-1)`, `childB q = p` daje `q = (p₂-p₁, p₁)`. -/





def klasaR1 (p : Node) : Fin 5 :=
  let a := p.1
  let x := a + 2 * (p.2 - p.1)
  if (x + 2) * (x + 2) < 5 * (a * a) then 0
  else if (x + 3) * (x + 3) < 5 * ((a+1) * (a+1)) then 1
  else if (x + 1) * (x + 1) < 5 * ((a+1) * (a+1)) then 2
  else if x * x + 1 < 5 * ((a+1) * (a+1)) + 2 * x then 3
  else 4







/-! ### ✅ Dwa z trzech pól `Transfer` (z `Transfer.lean`) dla `klasaR1` -/


/-! ## 6.  Część przejściowa — drugi składnik, którego komentarz OEIS nie ma -/

/-- Część przejściowa: węzły POZA `R`, czyli `a ≤ 7` lub `b = 0` (tj. `k = j`). -/
def cT (n : Nat) : Nat :=
  ((run n).2.1.filter (fun p => p.1 ≤ 7 || p.2 == p.1)).length

/-- ✅✅ **[M4] — DOWIEDZIONE DLA WSZYSTKICH `n ≥ 10`.**  `sorry #5` ZAMKNIĘTY.

    Dowód: `Bfs.lean`.  Aksjomaty: `propext`, `Classical.choice`, `Quot.sound`
    oraz DWA `native_decide` na faktach SKOŃCZONYCH i nazwanych:
    `Bfs.base_ok` (baza indukcji `n = 10..15`) i `Bfs.finB_true`
    (`⋃_{j≤9}(poziom j ∩ przejściowe)` ma `p.1 ≤ 8`, `p.2 ≤ 14`).

    🔑 DLACZEGO DAŁO SIĘ TO ZAMKNĄĆ, A `dynamics` NIE: region `R` jest ZAMKNIĘTY na obu
    dzieciach (`(j,k) ↦ (j,k+1)` i `(j,k) ↦ (k,j+k)`), więc żadne dziecko węzła z `R`
    nie jest przejściowe ⇒ **część przejściowa ewoluuje AUTONOMICZNIE** i nie potrzebuje
    A-LEMATU.  (Zgodne z `MOST.md [M7]`: „NIE stoi na: A-LEMACIE".)

    ⚠️ Droga jest INNA niż proza w `MOST.md`: tam [M4] idzie przez `ℓ`, [B1], [M2.1], [M3]
    i 36 certyfikatów skończonych.  Tu — wprost po `run`, przez specyfikację kroku BFS
    (`Bfs.mem_gen_succ`, `Bfs.seen_iff`) i silną indukcję po całej historii.
    Dwie niezależne drogi do tej samej liczby. -/
theorem transitional_nine (n : Nat) (hn : 10 ≤ n) : cT n = 9 :=
  A252864.Bfs.cT_nine n hn

/-! ## 7.  Teza główna

⚠️ ZNALEZISKO 🔴: z samego `dynamics` + `transitional_nine` da się wyprowadzić TYLKO
`n ≥ 13`.  Przypadek `n = 12` MUSI być osobnym twierdzeniem (rachunek skończony, [R5]).
W komentarzu OEIS „whence … for all n >= 12" sugeruje, że wychodzi z układu przejść.
NIE WYCHODZI — i widać to niezależnie w `Checks.charpoly_rec_fails_at_12`. -/

/-! ### 🔑 DRUGA DROGA — krótsza, i to ONA domyka `regime`

`SZKIELET_DOWODU.md` opisuje INNY łańcuch niż partycja Markowa powyżej:

    ② bilans kandydatów   a(n) = 2·a(n−1) − kolizje(n)          [PROVEN, def.]
    ⑤ LEMAT K             kolizje(n) = a(n−4) + a(n−5)          [ZWERYFIKOWANE n ≤ 31]
    ⑥ domknięcie          x⁵−2x⁴+x+1 = (x²−x−1)(x³−x²−1)        [PROVEN, algebra]

② nie wnosi treści formalnej (`kolizje(n)` jest Z DEFINICJI równe `2a(n−1) − a(n)`),
więc ② i ⑤ razem to JEDNO zdanie arytmetyczne — `five_term` poniżej.
⑥ jest tu udowodnione W CAŁOŚCI, bez `sorry` i bez `native_decide`.

⇒ **Ta droga zastępuje CZTERY luki (`A_lemma`, `dynamics`, `transitional_nine`,
  `regime`) jedną.**  Partycja Markowa powyżej zostaje jako mapa drugiej drogi
  i jako miejsce, gdzie znaleziono błędy we wpisie OEIS — ale `stoll` już przez
  nią NIE przechodzi. -/

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- Baza indukcji: `c(12) = 0`. -/
theorem base12 : a 12 = a 11 + a 9 := by
  -- 🟢 JĄDRO, nie kompilator: przez most `Tree.run_gen_eq` (HashSet ≡ lista).
  unfold a
  rw [Tree.run_gen_eq 12, Tree.run_gen_eq 11, Tree.run_gen_eq 9]
  decide
set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- Baza indukcji: `c(13) = 0`.  Rekurencja na `c` jest DRUGIEGO rzędu,
    więc dwa kolejne zera są konieczne — jedno nie wystarczy. -/
theorem base13 : a 13 = a 12 + a 10 := by
  -- 🟢 JĄDRO, nie kompilator: przez most `Tree.run_gen_eq` (HashSet ≡ lista).
  unfold a
  rw [Tree.run_gen_eq 13, Tree.run_gen_eq 12, Tree.run_gen_eq 10]
  decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- Przypadek `n = 12` — rachunek skończony, tu domknięty MASZYNOWO. -/
theorem case_twelve : a 12 = a 11 + a 9 := by
  -- 🟢 JĄDRO, nie kompilator: przez most `Tree.run_gen_eq` (HashSet ≡ lista).
  unfold a
  rw [Tree.run_gen_eq 12, Tree.run_gen_eq 11, Tree.run_gen_eq 9]
  decide

end A252864.Seq

end

section
-- module Transfer
/-
  A252864 — Transfer.lean.  UKŁAD PRZEJŚĆ ⟹ REKURENCJA.  ZERO `sorry`.


  Why this file exists.

  The OEIS entry states: "the resulting transfer system has characteristic
  polynomial x(x-1)(x^3-x^2-1), whence a(n) = a(n-1) + a(n-3)".
  That implication does not follow from Cayley-Hamilton alone.  Computed here
  and checked by the kernel:

      1ᵀ(M³ − M² − I) = (−1, 1, 2, 0, −1)  ≠  0        ⇐ Cayley-Hamilton is not sufficient
      1ᵀ M² w = 0

  czyli   a(n) − a(n−1) − a(n−3)  =  −9 + (−1,1,2,0,−1)·v(n−3).
  Wielomian charakterystyczny ma DODATKOWĄ wartość własną 1 (czynnik `(x−1)`),
  która się NIE kasuje.  Sam `M` nie daje rekurencji — dla dowolnego `v(10)`
  teza jest FAŁSZYWA.

  🔑 CZEGO BRAKOWAŁO — PRAWO ZACHOWANIA, którego nie ma w żadnym pliku prozy:

      s = (0, 1, 1, 0, −1)   spełnia   s·M = s   ORAZ   s·w = 0

  czyli `v₁ + v₂ − v₄` jest WIELKOŚCIĄ ZACHOWANĄ układu.  Z `s·v(10) = 8` wynika
  `s·v(n) = 8` dla wszystkich n, a stąd `(−1,1,2,0,−1)·v(n) = 9` — i dopiero to
  domyka rekurencję.

  ⇒ Układ przejść potrzebuje TRZECH danych, nie jednej: macierzy `M`, napływu `w`
    i WARUNKU POCZĄTKOWEGO na `v(10)`.  Trzeci składnik w prozie nie występuje.

  Wszystko poniżej jest udowodnione — zero `sorry`, zero `native_decide`.
-/

namespace A252864.Seq

open A252864.Tree

/-- Suma liczności pięciu klas na poziomie `n`. -/
def Sv (klasa : Node → Fin 5) (n : Nat) : Nat :=
  v klasa n 0 + v klasa n 1 + v klasa n 2 + v klasa n 3 + v klasa n 4

/-- **Układ przejść** dla konkretnej funkcji klasyfikującej.

    Trzy pola, bo trzy są potrzebne — i to jest teza tego pliku:
    * `dyn`   — dynamika afiniczna `v(n) = M·v(n−1) + w` (to jest w prozie),
    * `ini_C` — wartość zachowana `v₁ + v₂ − v₄ = 8` w `n = 10`  (tego w prozie NIE MA),
    * `ini_G` — `(−1,1,2,0,−1)·v(10) = 9`                        (tego w prozie NIE MA).

    ⚠️ Bez dwóch ostatnich pól teza `regime` jest FAŁSZYWA, a nie tylko nieudowodniona.
    Świadek: `transfer_needs_initial_condition` na końcu pliku. -/
structure Transfer (klasa : Node → Fin 5) : Prop where
  dyn : ∀ n, 10 ≤ n → ∀ j, v klasa n j =
    (List.finRange 5).foldl (fun acc k => acc + M j k * v klasa (n - 1) k) 0 + w j
  ini_C : v klasa 10 1 + v klasa 10 2 = v klasa 10 4 + 8
  ini_G : v klasa 10 1 + 2 * v klasa 10 2 = v klasa 10 0 + v klasa 10 4 + 9

variable {klasa : Node → Fin 5}

/-! ### Dynamika rozpisana na pięć równań (postać macierzowa jest nieczytelna dla `omega`) -/

theorem d0 (h : Transfer klasa) {n} (hn : 10 ≤ n) :
    v klasa n 0 = v klasa (n - 1) 4 + 7 := by
  rw [h.dyn n hn 0]; simp [M, w, List.finRange]

theorem d1 (h : Transfer klasa) {n} (hn : 10 ≤ n) :
    v klasa n 1 = v klasa (n - 1) 3 := by
  rw [h.dyn n hn 1]; simp [M, w, List.finRange]

theorem d2 (h : Transfer klasa) {n} (hn : 10 ≤ n) :
    v klasa n 2 = v klasa (n - 1) 1 + v klasa (n - 1) 2 := by
  rw [h.dyn n hn 2]; simp [M, w, List.finRange]

theorem d3 (h : Transfer klasa) {n} (hn : 10 ≤ n) :
    v klasa n 3 = v klasa (n - 1) 2 := by
  rw [h.dyn n hn 3]; simp [M, w, List.finRange]

theorem d4 (h : Transfer klasa) {n} (hn : 10 ≤ n) :
    v klasa n 4 = v klasa (n - 1) 3 + v klasa (n - 1) 4 := by
  rw [h.dyn n hn 4]; simp [M, w, List.finRange]

/-! ### 🔑 PRAWO ZACHOWANIA

`s = (0,1,1,0,−1)` jest LEWYM wektorem własnym `M` z wartością własną 1, a `s·w = 0`.
Dlatego `v₁ + v₂ − v₄` nie zmienia się nigdy.  W ℕ zapisujemy to bez odejmowania. -/

theorem conserved_step (h : Transfer klasa) : ∀ k,
    v klasa (10 + k) 1 + v klasa (10 + k) 2 = v klasa (10 + k) 4 + 8 := by
  intro k
  induction k with
  | zero => simpa using h.ini_C
  | succ k ih =>
      have hn : (10 : Nat) ≤ 10 + (k + 1) := by omega
      have hs : 10 + (k + 1) - 1 = 10 + k := by omega
      have e1 := d1 h hn
      have e2 := d2 h hn
      have e4 := d4 h hn
      rw [hs] at e1 e2 e4
      omega

/-- Wartość zachowana, w wygodnej postaci. -/
theorem conserved (h : Transfer klasa) {n} (hn : 10 ≤ n) :
    v klasa n 1 + v klasa n 2 = v klasa n 4 + 8 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact conserved_step h k

/-- 🔑 Z prawa zachowania: `(−1,1,2,0,−1)·v(n) = 9` dla każdego `n ≥ 10`.
    To jest DOKŁADNIE ta wielkość, która sterowała resztą w Cayleyu–Hamiltonie. -/
theorem gval (h : Transfer klasa) {n} (hn : 10 ≤ n) :
    v klasa n 1 + 2 * v klasa n 2 = v klasa n 0 + v klasa n 4 + 9 := by
  rcases Nat.lt_or_ge n 11 with h11 | h11
  · have he : n = 10 := by omega
    subst he; exact h.ini_G
  · have hc := conserved h (show (10 : Nat) ≤ n - 1 by omega)
    have e0 := d0 h hn
    have e1 := d1 h hn
    have e2 := d2 h hn
    have e4 := d4 h hn
    omega

/-! ### Teza: układ przejść + część przejściowa ⟹ rekurencja Stolla dla n ≥ 13 -/

theorem regime_of_transfer (h : Transfer klasa)
    (hcT : ∀ n, 10 ≤ n → cT n = 9)
    (hpart : ∀ n, 10 ≤ n → a n = cT n + Sv klasa n)
    (n : Nat) (hn : 13 ≤ n) :
    a n = a (n - 1) + a (n - 3) := by
  have h1 : (10 : Nat) ≤ n := by omega
  have h2 : (10 : Nat) ≤ n - 1 := by omega
  have h3 : (10 : Nat) ≤ n - 2 := by omega
  have h4 : (10 : Nat) ≤ n - 3 := by omega
  have s1 : n - 1 - 1 = n - 2 := by omega
  have s2 : n - 2 - 1 = n - 3 := by omega
  -- poziom n  ⟵ n−1
  have A0 := d0 h h1; have A1 := d1 h h1; have A2 := d2 h h1
  have A3 := d3 h h1; have A4 := d4 h h1
  -- poziom n−1 ⟵ n−2
  have B0 := d0 h h2; have B1 := d1 h h2; have B2 := d2 h h2
  have B3 := d3 h h2; have B4 := d4 h h2
  rw [s1] at B0 B1 B2 B3 B4
  -- poziom n−2 ⟵ n−3
  have C0 := d0 h h3; have C1 := d1 h h3; have C2 := d2 h h3
  have C3 := d3 h h3; have C4 := d4 h h3
  rw [s2] at C0 C1 C2 C3 C4
  -- prawo zachowania na poziomie n−3
  have hg := gval h h4
  -- przejście od `v` do `a`
  have p0 := hpart n h1
  have p1 := hpart (n - 1) h2
  have p3 := hpart (n - 3) h4
  have t0 := hcT n h1
  have t1 := hcT (n - 1) h2
  have t3 := hcT (n - 3) h4
  simp only [Sv] at p0 p1 p3
  omega

/-! ### 🔴 KONTROLA UJEMNA — czy te dwa warunki początkowe są NAPRAWDĘ potrzebne?

Bez nich teza jest fałszywa.  Świadek jest jawny i skończony: weź układ, w którym
dynamika zachodzi, ale `v(10)` jest inne.  Wtedy `(−1,1,2,0,−1)·v(10) ≠ 9` i już
pierwszy krok rekurencji pada.  Poniżej rachunek na liczbach — bez niego cały ten
plik byłby „mechanizmem", którego nikt nie sprawdził. -/



end A252864.Seq

end

section
-- module FiveTerm
/-
  A252864 — FiveTerm.lean.  REDUKCJA `five_term` DO `dynamics`.
  Lean 4.34.0-rc2, BEZ Mathlib.

  PO CO TEN PLIK ISTNIEJE
  -----------------------
  `Sequence.lean` ma dziś DWA `sorry` wyglądające na niezależne dziury:
    · `dynamics`  (S5) — `v(n) = M·v(n−1) + w`, czyli thm:dynamics z pracy,
    · `five_term` (S6) — LEMAT K, „druga droga”, omijająca partycję Markowa.
  NIE SĄ niezależne.  Ten plik dowodzi maszynowo:

        Transfer klasaR1   ⟹   five_term

  Droga jest dokładnie ta z pracy (`A252864_proof.tex`):
        thm:dynamics → lem:conserved + lem:second → thm:r9 → cor:regime → five_term.

  ⚠️ CO TO **NIE** JEST: to NIE usuwa `sorry` z `Seq.five_term`.  Brakującym
  wejściem jest pole `Transfer.dyn`, czyli `Seq.dynamics`, a ono stoi na A-LEMACIE
  (`Seq.A_lemma` → `ALemat.core_le_dual`).  Melduję REDUKCJĘ, nie domknięcie.

  🔴 BRAK CYRKULARNOŚCI — sprawdzalny maszynowo:
  nic poniżej nie używa `five_term`, `pair`, `regime`, `stoll` ani `LemmaK`.
  Wejścia: `Transfer` (hipoteza), `transitional_nine` (dowiedzione),
  `base12` (skończony rachunek n = 12), `run_spec` + `invariant_j_le_k` (dowiedzione).
-/

namespace A252864.Seq

open A252864.Tree

/-! ## 0.  Niezmiennik `j ≤ k` na całym pokoleniu

Potrzebny, bo „przejściowe” (`p.1 ≤ 7 ∨ p.2 = p.1`) i `R` (`8 ≤ p.1 ∧ p.1 < p.2`)
dopełniają się DOPIERO przy `p.1 ≤ p.2`.  Bez tego partycja jest nieprawdziwa. -/

theorem mem_gen_le {n : Nat} {p : Node} (h : p ∈ (run n).2.1) : p.1 ≤ p.2 :=
  invariant_j_le_k p n (((run_spec n).2 p).mp h).1

/-! ## 1.  Kombinatoryka list — liczenie bez `if` w celu -/

private theorem lfc_pos (P : Node → Bool) (q : Node) (K : List Node) (h : P q = true) :
    ((q :: K).filter P).length = (K.filter P).length + 1 := by
  rw [List.filter_cons, if_pos h, List.length_cons]

private theorem lfc_neg (P : Node → Bool) (q : Node) (K : List Node) (h : P q = false) :
    ((q :: K).filter P).length = (K.filter P).length := by
  have hn : ¬ (P q = true) := by rw [h]; exact Bool.false_ne_true
  rw [List.filter_cons, if_neg hn]

private theorem fin5_cases (c : Fin 5) : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 := by
  have hlt := c.isLt
  have h0 : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 ∨ c.val = 4 := by omega
  rcases h0 with h | h | h | h | h
  · exact Or.inl (Fin.eq_of_val_eq h)
  · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
  · exact Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.eq_of_val_eq h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.eq_of_val_eq h))))

/-- Suma liczności pięciu klas wewnątrz dowolnego predykatu `R` = liczność `R`. -/
private theorem sum_classes (kl : Node → Fin 5) (R : Node → Bool) : ∀ L : List Node,
    (L.filter (fun p => R p && kl p == 0)).length
      + (L.filter (fun p => R p && kl p == 1)).length
      + (L.filter (fun p => R p && kl p == 2)).length
      + (L.filter (fun p => R p && kl p == 3)).length
      + (L.filter (fun p => R p && kl p == 4)).length
    = (L.filter R).length := by
  intro L
  induction L with
  | nil => rfl
  | cons q K ih =>
      by_cases hR : R q = true
      · have hb : ∀ j : Fin 5, (R q && (kl q == j)) = (kl q == j) := by
          intro j; rw [hR, Bool.true_and]
        have h5 := fin5_cases (kl q)
        rw [lfc_pos R q K hR]
        rcases h5 with h | h | h | h | h
        · rw [lfc_pos _ q K (by rw [hb 0, h]; decide),
              lfc_neg _ q K (by rw [hb 1, h]; decide),
              lfc_neg _ q K (by rw [hb 2, h]; decide),
              lfc_neg _ q K (by rw [hb 3, h]; decide),
              lfc_neg _ q K (by rw [hb 4, h]; decide)]
          omega
        · rw [lfc_neg _ q K (by rw [hb 0, h]; decide),
              lfc_pos _ q K (by rw [hb 1, h]; decide),
              lfc_neg _ q K (by rw [hb 2, h]; decide),
              lfc_neg _ q K (by rw [hb 3, h]; decide),
              lfc_neg _ q K (by rw [hb 4, h]; decide)]
          omega
        · rw [lfc_neg _ q K (by rw [hb 0, h]; decide),
              lfc_neg _ q K (by rw [hb 1, h]; decide),
              lfc_pos _ q K (by rw [hb 2, h]; decide),
              lfc_neg _ q K (by rw [hb 3, h]; decide),
              lfc_neg _ q K (by rw [hb 4, h]; decide)]
          omega
        · rw [lfc_neg _ q K (by rw [hb 0, h]; decide),
              lfc_neg _ q K (by rw [hb 1, h]; decide),
              lfc_neg _ q K (by rw [hb 2, h]; decide),
              lfc_pos _ q K (by rw [hb 3, h]; decide),
              lfc_neg _ q K (by rw [hb 4, h]; decide)]
          omega
        · rw [lfc_neg _ q K (by rw [hb 0, h]; decide),
              lfc_neg _ q K (by rw [hb 1, h]; decide),
              lfc_neg _ q K (by rw [hb 2, h]; decide),
              lfc_neg _ q K (by rw [hb 3, h]; decide),
              lfc_pos _ q K (by rw [hb 4, h]; decide)]
          omega
      · have hR0 : R q = false := by
          cases hb2 : R q with
          | false => rfl
          | true => exact absurd hb2 hR
        have hb : ∀ j : Fin 5, (R q && (kl q == j)) = false := by
          intro j; rw [hR0, Bool.false_and]
        rw [lfc_neg R q K hR0,
            lfc_neg _ q K (hb 0), lfc_neg _ q K (hb 1), lfc_neg _ q K (hb 2),
            lfc_neg _ q K (hb 3), lfc_neg _ q K (hb 4)]
        exact ih

/-- Część przejściowa i region `R` dopełniają się — na liście z niezmiennikiem `j ≤ k`. -/
private theorem split_TR : ∀ L : List Node, (∀ p ∈ L, p.1 ≤ p.2) →
    (L.filter (fun p => p.1 ≤ 7 || p.2 == p.1)).length
      + (L.filter (fun p => 8 ≤ p.1 && p.1 < p.2)).length = L.length := by
  intro L
  induction L with
  | nil => intro _; rfl
  | cons q K ih =>
      intro h
      have hq : q.1 ≤ q.2 := h q (List.mem_cons_self ..)
      have ih' := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
      by_cases h8 : 8 ≤ q.1 ∧ q.1 < q.2
      · have x1 : decide (q.1 ≤ 7) = false := by
          simp only [decide_eq_false_iff_not]; omega
        have x2 : (q.2 == q.1) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]; omega
        have x3 : decide (8 ≤ q.1) = true := by
          simp only [decide_eq_true_eq]; omega
        have x4 : decide (q.1 < q.2) = true := by
          simp only [decide_eq_true_eq]; omega
        have b1 : (decide (q.1 ≤ 7) || (q.2 == q.1)) = false := by rw [x1, x2]; rfl
        have b2 : (decide (8 ≤ q.1) && decide (q.1 < q.2)) = true := by rw [x3, x4]; rfl
        rw [lfc_neg _ q K b1, lfc_pos _ q K b2, List.length_cons]
        omega
      · have hcase : q.1 ≤ 7 ∨ q.2 = q.1 := by
          by_cases hc : 8 ≤ q.1
          · have hlt : ¬ (q.1 < q.2) := fun hx => h8 ⟨hc, hx⟩
            right; omega
          · left; omega
        have b1 : (decide (q.1 ≤ 7) || (q.2 == q.1)) = true := by
          rcases hcase with hc | hc
          · have : decide (q.1 ≤ 7) = true := by simp only [decide_eq_true_eq]; omega
            rw [this]; rfl
          · have : (q.2 == q.1) = true := by simp only [beq_iff_eq]; omega
            rw [this]; exact Bool.or_true _
        have b2 : (decide (8 ≤ q.1) && decide (q.1 < q.2)) = false := by
          by_cases hc : 8 ≤ q.1
          · have hlt : ¬ (q.1 < q.2) := fun hx => h8 ⟨hc, hx⟩
            have : decide (q.1 < q.2) = false := by
              simp only [decide_eq_false_iff_not]; exact hlt
            rw [this]; exact Bool.and_false _
          · have : decide (8 ≤ q.1) = false := by
              simp only [decide_eq_false_iff_not]; exact hc
            rw [this]; rfl
        rw [lfc_pos _ q K b1, lfc_neg _ q K b2, List.length_cons]
        omega

/-! ## 2.  PARTYCJA DLA WSZYSTKICH `n` — bez `native_decide`

W repo stało to tylko jako `partition_complete` przez `native_decide` dla `n ≤ 32`,
a `regime_of_transfer` żąda jej dla WSZYSTKICH `n ≥ 10`.  To była realna dziura
(zamknięta zaufaniem do kompilatora na skończonym wycinku). -/

theorem partition_all (kl : Node → Fin 5) (n : Nat) : a n = cT n + Sv kl n := by
  have hinv : ∀ p ∈ (run n).2.1, p.1 ≤ p.2 := fun p hp => mem_gen_le hp
  have hTR := split_TR (run n).2.1 hinv
  have hC := sum_classes kl (fun p => 8 ≤ p.1 && p.1 < p.2) (run n).2.1
  simp only [a, cT, Sv, v]
  omega

/-! ## 3.  thm:r9 — `R c_R(n) = 9` dla `n ≥ 13`, zapis bez odejmowania w ℕ

Dowód = iteracja dynamiki na trzech poziomach + dwa niezmienniki
(`conserved`, `gval`), dokładnie jak `A252864_proof.tex:1029-1048`. -/

variable {klasa : Node → Fin 5}


/-! ## 4.  cor:regime — rekurencja na `a` z dynamiki, BEZ `five_term` -/

theorem regime_of_dynamics (h : Transfer klasa) (n : Nat) (hn : 13 ≤ n) :
    a n = a (n - 1) + a (n - 3) :=
  regime_of_transfer h (fun m hm => transitional_nine m hm)
    (fun m _ => partition_all klasa m) n hn

/-- Pełna rekurencja Stolla z dynamiki: `n ≥ 13` z `regime_of_dynamics`,
    `n = 12` ze skończonego rachunku `base12` (thm:n12 pracy). -/
theorem stoll_of_transfer (h : Transfer klasa) (n : Nat) (hn : 12 ≤ n) :
    a n = a (n - 1) + a (n - 3) := by
  rcases Nat.lt_or_ge n 13 with hlt | hge
  · have h12 : n = 12 := by omega
    subst h12
    exact base12
  · exact regime_of_dynamics h n hge

/-! ## 5.  🔑 TEZA TEGO PLIKU — `five_term` JAKO WNIOSEK, NIE JAKO OGNIWO

`a(n) − 2a(n−1) + a(n−4) + a(n−5) = 0` wynika z rekurencji trójczłonowej
na trzech kolejnych poziomach `n, n−1, n−2`.  Przy `k = 0` poziom `n−2` schodzi
do `12`, którego dynamika NIE obejmuje (`rem:13` pracy: próg 13 jest ostry) —
tam wchodzi skończony rachunek `base12` (thm:n12 pracy). -/

theorem five_term_of_transfer (h : Transfer klasa) (k : Nat) :
    a (k + 14) + a (k + 10) + a (k + 9) = 2 * a (k + 13) := by
  have e14 : a (k + 14) = a (k + 13) + a (k + 11) := by
    have hx := regime_of_dynamics h (k + 14) (by omega)
    have p1 : k + 14 - 1 = k + 13 := by omega
    have p3 : k + 14 - 3 = k + 11 := by omega
    rw [p1, p3] at hx; exact hx
  have e13 : a (k + 13) = a (k + 12) + a (k + 10) := by
    have hx := regime_of_dynamics h (k + 13) (by omega)
    have p1 : k + 13 - 1 = k + 12 := by omega
    have p3 : k + 13 - 3 = k + 10 := by omega
    rw [p1, p3] at hx; exact hx
  have e12 : a (k + 12) = a (k + 11) + a (k + 9) := by
    have hx := stoll_of_transfer h (k + 12) (by omega)
    have p1 : k + 12 - 1 = k + 11 := by omega
    have p3 : k + 12 - 3 = k + 9 := by omega
    rw [p1, p3] at hx; exact hx
  omega

/-! ## 6.  Wersja wyspecjalizowana do `klasaR1` — ta, o którą chodzi w repo.

Dwa z trzech pól struktury `Transfer klasaR1` SĄ w repo domknięte
(`transfer_ini_C_klasaR1`, `transfer_ini_G_klasaR1`).  Brakuje WYŁĄCZNIE `dyn`. -/

end A252864.Seq

end

section
-- module _FINAL_Jadro
/-
  A252864 — `_FINAL_Jadro.lean`.  DWA POLA POCZĄTKOWE `Transfer klasaR1`
  POLICZONE PRZEZ **JĄDRO** (`decide`), NIE PRZEZ KOMPILATOR (`native_decide`).

  W repo `Sequence.lean:852,856` domyka je `native_decide`, co wnosi do tezy
  aksjomaty `Seq.transfer_ini_{C,G}_klasaR1._native.native_decide.ax_1_1`
  (rodzina `Lean.ofReduceBool`) — teza ufałaby wtedy KOMPILATOROWI, nie JĄDRU.

  🔑 MECHANIZM: `decide` NIE potrafi zredukować `Std.HashSet` (pada „reduction got
  stuck").  Most listowy `Tree.run_gen_eq n : (run n).2.1 = (runL n).2.1` zamienia
  worek mieszający na czystą listę — ten sam wzorzec, co `Seq.base12` (`Sequence.lean:954`).
  Poziom 10, obie liczby razem: ~13 s reduktora jądra.

  ⚠️ ZDANIA SĄ IDENTYCZNE co do znaku z `Sequence.lean:852,856` — zmienia się
  WYŁĄCZNIE dowód.  `Sequence.lean` pozostaje NIETKNIĘTY.
-/

namespace A252864.Final

open A252864.Tree A252864.Seq

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- `Transfer.ini_C` dla `klasaR1` — 🟢 JĄDRO (`decide`), nie kompilator.
    Liczbowo: `v(10) = (10,5,11,8,8)`, więc `5 + 11 = 8 + 8`. -/
theorem ini_C_jadro : v klasaR1 10 1 + v klasaR1 10 2 = v klasaR1 10 4 + 8 := by
  unfold v
  rw [Tree.run_gen_eq 10]
  decide

set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
/-- `Transfer.ini_G` dla `klasaR1` — 🟢 JĄDRO (`decide`), nie kompilator.
    Liczbowo: `5 + 2·11 = 10 + 8 + 9`. -/
theorem ini_G_jadro :
    v klasaR1 10 1 + 2 * v klasaR1 10 2 = v klasaR1 10 0 + v klasaR1 10 4 + 9 := by
  unfold v
  rw [Tree.run_gen_eq 10]
  decide

end A252864.Final

end

section
-- module Final
/-
  A252864 — `Final.lean`.  DOMKNIĘCIE ŁAŃCUCHA `stoll` BEZ `sorry`.
  Lean 4, BEZ Mathlib.

  PO CO TEN PLIK ISTNIEJE — obejście CYKLU IMPORTÓW, nie nowa matematyka.
  ------------------------------------------------------------------------
  · `FiveTerm.lean:255` ma `five_term_of_dyn` — bierze JEDNĄ hipotezę `hdyn`
    (dynamikę `v klasaR1`) i oddaje LEMAT K.
  · `_DYN2_W0/W12/W3/W4` mają pięć wierszy tej dynamiki, DOWIEDZIONYCH,
    ale w terminach LOKALNYCH kopii `vv`/`klR`/`MM`/`ww` z `_DYN2_Ksztalt`.
  · `FiveTerm` importuje `Sequence`, więc dowodu `five_term` NIE DA SIĘ wstawić
    w `Sequence.lean` — byłby cykl.  Ten moduł stoi OBOK: importuje oba drzewa
    (`FiveTerm` i `_DYN2_*`), które nie zależą od siebie nawzajem.

  🟢 MOST `vv klR ≡ Seq.v klasaR1` JEST DEFINICYJNY — cztery `rfl` w
     `_FINAL_probe1.lean` (0,754 s).  Nie ma tu żadnego nowego rozumowania.

  ⚠️ `Sequence.five_term` z `sorry` ZOSTAJE nietknięty — jest świadkiem starej
     drogi.  Ten plik NIE modyfikuje `Sequence.lean` ani `FiveTerm.lean`.
-/

namespace A252864.Final

open A252864.Tree A252864.Seq A252864.DYN2

/-! ## 1.  ZŁOŻENIE PIĘCIU WIERSZY W JEDNO ZDANIE `hdyn`

Rozbicie po `j : Fin 5` przez wyczerpanie — wzorzec wzięty z `_DYN2_W0.lean:115`.
Każdy przypadek: `rhs_j` (kształt `foldl`, `_DYN2_Ksztalt`) + `row_j` (treść).
Most `vv klR ≡ v klasaR1`, `MM ≡ M`, `ww ≡ w` działa przez `rfl`, więc `exact`
przechodzi bez ani jednego `rw`. -/

theorem dyn_klasaR1 : ∀ n, 10 ≤ n → ∀ j, v klasaR1 n j =
    (List.finRange 5).foldl (fun acc k => acc + M j k * v klasaR1 (n - 1) k) 0 + w j := by
  intro n hn j
  have hfin5 : ∀ x : Fin 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases hfin5 j with rfl | rfl | rfl | rfl | rfl
  · exact (DYN2.row0 n hn).trans (DYN2.rhs_0 DYN2.klR (n - 1)).symm
  · exact (DYN2.row1 n hn).trans (DYN2.rhs_1 DYN2.klR (n - 1)).symm
  · exact (DYN2.row2 n hn).trans (DYN2.rhs_2 DYN2.klR (n - 1)).symm
  · exact (DYN2.row3 n (by omega)).trans (DYN2.rhs_3 DYN2.klR (n - 1)).symm
  · exact (DYN2.row4 n (by omega)).trans (DYN2.rhs_4 DYN2.klR (n - 1)).symm

/-! ## 2.  LEMAT K — bez `sorry` -/

/-- **[LEMAT K]** — to samo zdanie co `Seq.five_term`, ale DOWIEDZIONE.

    ⚠️ NIE przez `five_term_of_dyn`: ono ma zaszyte `transfer_ini_{C,G}_klasaR1`,
    które w repo idą przez `native_decide`.  Wołam `five_term_of_transfer` wprost,
    podając strukturę `Transfer klasaR1` z polami POCZĄTKOWYMI Z JĄDRA
    (`_FINAL_Jadro.lean`).  Efekt: ZERO aksjomatów kompilatora w całym łańcuchu. -/
theorem five_term_proved (k : Nat) :
    a (k + 14) + a (k + 10) + a (k + 9) = 2 * a (k + 13) :=
  five_term_of_transfer (klasa := klasaR1)
    { dyn := dyn_klasaR1
      ini_C := ini_C_jadro
      ini_G := ini_G_jadro } k

/-! ## 3.  POWTÓRZONE OGNIWA `pair → regime → stoll`

Dowody skopiowane 1:1 z `Sequence.lean:978-1013`; JEDYNA zmiana to
`five_term k` → `five_term_proved k` w `pair`. -/

theorem pair (k : Nat) :
    a (k + 12) = a (k + 11) + a (k + 9) ∧ a (k + 13) = a (k + 12) + a (k + 10) := by
  induction k with
  | zero => exact ⟨base12, base13⟩
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show a (k + 14) = a (k + 13) + a (k + 11)
      have hK := five_term_proved k
      have h1 := ih.1
      have h2 := ih.2
      omega

theorem regime (n : Nat) (hn : 13 ≤ n) : a n = a (n - 1) + a (n - 3) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have e1 : 13 + k - 1 = k + 12 := by omega
  have e3 : 13 + k - 3 = k + 10 := by omega
  have e0 : 13 + k = k + 13 := by omega
  rw [e1, e3, e0]
  exact (pair k).2

/-- **KONJEKTURA STOLLA (MathOverflow 195207, 2015) — BEZ `sorry`.** -/
theorem stoll_proved (n : Nat) (hn : 12 ≤ n) : a n = a (n - 1) + a (n - 3) := by
  rcases Nat.lt_or_ge n 13 with h | h
  · have h12 : n = 12 := by omega
    subst h12; exact case_twelve
  · exact regime n h

end A252864.Final

end

section
-- module _BRAMA
/-
  ══════════════════════════════════════════════════════════════════════════════
  _BRAMA.lean — MOST między ZAMROŻONĄ TEZĄ (`TEZA.lean`) a naszym drzewem dowodu.
  ══════════════════════════════════════════════════════════════════════════════

  `TEZA.lean` jest samowystarczalny: definiuje własny ciąg `TEZA.A` i własne
  zdanie `TEZA.StollConjecture`.  Nasze drzewo dowodu operuje na `A252864.Seq.a`.
  Gdyby nikt tych dwóch rzeczy nie zszył MASZYNOWO, moglibyśmy udowodnić coś
  innego, niż zamroziliśmy — dokładnie ten błąd, przed którym chroni
  `openai/ten-proofs` (porównanie tezy z pliku-wyzwania z tezą z pliku-dowodu,
  u nich 38/38 identycznych znak w znak).

  Ten plik robi to porównanie NIE OKIEM, tylko elaboratorem:
  · `A_eq_a`               — `TEZA.A = Seq.a` jako funkcje (dowód, nie deklaracja)
  · `teza_to_dokladnie_a252864` — zamrożone zdanie ⟺ zdanie o `Seq.a`
  · `teza_z_drzewa`        — TYP tego twierdzenia to STAŁA `TEZA.StollConjecture`.
    Gdyby ktoś zmienił którekolwiek zdanie, ten plik przestałby się elaborować.

  ⚠️ `teza_z_drzewa` będzie miało `sorryAx`, dopóki `Seq.stoll` ma `sorry`.
     To jest cel: brama ma pokazywać PRAWDĘ o stanie drzewa, nie zieloną lampkę.
-/

namespace A252864.BRAMA

/-! ## ① Most: nasz ciąg z drzewa i ciąg z zamrożonej tezy to ten sam ciąg. -/


theorem stepAllL_eq : TEZA.stepAllL = Tree.stepAllL := rfl

theorem runL_eq : ∀ n : Nat, TEZA.runL n = Tree.runL n := by
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
      show TEZA.runL (k+1) = Tree.runL (k+1)
      simp only [TEZA.runL, Tree.runL, ih, stepAllL_eq]

/-- 🔑 `TEZA.A` (zamrożona teza) = `A252864.Seq.a` (nasze drzewo dowodu). -/
theorem A_eq_a : ∀ n : Nat, TEZA.A n = A252864.Seq.a n := by
  intro n
  show (TEZA.runL n).2.1.length = (Tree.run n).2.1.length
  rw [Tree.run_gen_eq n, runL_eq n]

/-! ## ② Porównanie zdań — maszynowe, nie okiem. -/


/-! ## ③ WERDYKT: czy zamrożona teza WYNIKA z naszego drzewa.
    Typ poniżej to STAŁA `TEZA.StollConjecture` — nie kopia, nie parafraza. -/

theorem teza_z_drzewa : TEZA.StollConjecture := by
  intro n hn
  rw [A_eq_a, A_eq_a, A_eq_a]
  exact Final.stoll_proved n hn




end A252864.BRAMA

end

section
-- module _BRAMA_audyt
/-
  _BRAMA_audyt.lean — WYPIS AKSJOMATÓW dla bramy wierności.
  Nic tu nie dowodzimy; ten plik tylko drukuje, na czym stoi każde twierdzenie.
  Parsuje go `_BRAMA.py` i porównuje z białą listą z `../TEZA.json`.

  Czytaj tak:
    · `[propext, Classical.choice, Quot.sound]` — czysty dowód
    · `Lean.ofReduceBool` DOŁOŻONE  — `native_decide`: ufamy KOMPILATOROWI, nie jądru
    · `sorryAx` DOŁOŻONE            — to NIE jest dowód, to jest luka
-/

/-! ### BLOK A — zamrożona teza i most.  Tu `sorryAx` = konjektura NIEDOWIEDZIONA. -/
end

namespace OMA.P_oeis_a252864

theorem runL_eq (n : Nat) : OMA.S_oeis_a252864.runL n = A252864.TEZA.runL n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [OMA.S_oeis_a252864.runL, A252864.TEZA.runL, ih]
    rfl

theorem A_eq (n : Nat) : OMA.S_oeis_a252864.A n = A252864.TEZA.A n := by
  unfold OMA.S_oeis_a252864.A A252864.TEZA.A
  rw [runL_eq]

end OMA.P_oeis_a252864

theorem OMA.solution : type_of% @OMA.S_oeis_a252864.main := by
  intro n hn
  rw [OMA.P_oeis_a252864.A_eq, OMA.P_oeis_a252864.A_eq, OMA.P_oeis_a252864.A_eq]
  exact A252864.BRAMA.teza_z_drzewa n hn
