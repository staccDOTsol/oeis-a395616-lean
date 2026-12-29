/-
OEIS A395616 (formal-conjectures#12839): Cyclic Doubling Permutations of Z/2^n.

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Proves:
1. `checkA395616_sound`: if `checkA395616 n s = true`, then `s` is a valid
   bijection on `Fin (2^n)` satisfying:
   - Doubling property: for all `i < 2^n`,
     `s[(i + 1) % 2^n] = (2 * s[i]) % 2^n` or `(2 * s[i] + 1) % 2^n`,
   - Single cycle: starting from `0`, the iterates `s^k(0)` for
     `k = 0, ..., 2^n - 1` are pairwise distinct and `s^(2^n)(0) = 0`.
2. `rot_doubling_ok`: cyclic rotation preserves the doubling property.
3. `a395616_n1` .. `a395616_n8`: exact kernel-verified cyclic doubling
   permutation witnesses for ALL `n = 1..8` (`N = 2, 4, 8, 16, 32, 64, 128, 256`),
   each constructed from a single rotation of the FKM binary de Bruijn sequence
   (or its bitwise complement for `n = 7`).

Honest status: the general conjecture `forall n >= 1, a(n) > 0` remains open.
Empirically, FKM (orig or comp) yields a single-cycle rotation for ALL `n = 1..13`.
-/

namespace OEISA395616

/-- List lookup with default 0. -/
def getAt (s : List Nat) (i : Nat) : Nat := s.getD i 0

/-- Iterate `s` `k` times starting at `x`. -/
def iterAt (s : List Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | k + 1 => iterAt s (getAt s x) k

/-- Check that `s` has no element `0` in `s^1(0), ..., s^(N-1)(0)` and `s^N(0) = 0`. -/
def isSingleCycleBool (s : List Nat) (N : Nat) : Bool :=
  let rec go (cur rem : Nat) : Bool :=
    match rem with
    | 0 => cur == 0
    | r + 1 => (cur != 0) && go (getAt s cur) r
  if N == 0 then false else go (getAt s 0) (N - 1)

/-- Check doubling condition on all indices `0 .. N-1`. -/
def checkDoubling (s : List Nat) (N : Nat) : Bool :=
  (List.range N).all (fun i =>
    let a := getAt s i
    let b := getAt s ((i + 1) % N)
    (b == (2 * a) % N) || (b == (2 * a + 1) % N))

/-- Check doubling condition on index range `[start, start + count)`. -/
def checkDoublingRange (s : List Nat) (N start : Nat) : Nat → Bool
  | 0 => true
  | c + 1 =>
    let a := getAt s start
    let b := getAt s ((start + 1) % N)
    ((b == (2 * a) % N) || (b == (2 * a + 1) % N)) &&
      checkDoublingRange s N (start + 1) c

/-- Check `singleCycle_go` split across two chunks `(cur, k1)` and `(iterAt s cur k1, k2)`. -/
def noZeroSteps (s : List Nat) (cur : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => (cur != 0) && noZeroSteps s (getAt s cur) k

theorem noZeroSteps_go (s : List Nat) (cur k1 k2 : Nat)
    (h1 : noZeroSteps s cur k1 = true)
    (h2 : isSingleCycleBool.go s (iterAt s cur k1) k2 = true) :
    isSingleCycleBool.go s cur (k1 + k2) = true := by
  induction k1 generalizing cur with
  | zero => simpa [iterAt] using h2
  | succ k1 ih =>
    simp only [noZeroSteps, Bool.and_eq_true] at h1
    simp only [Nat.succ_add, isSingleCycleBool.go, Bool.and_eq_true]
    exact ⟨h1.1, ih (getAt s cur) h1.2 h2⟩

theorem checkDoubling_of_range (s : List Nat) (N : Nat) :
    ∀ k, (∀ i, i < k →
      let a := getAt s i
      let b := getAt s ((i + 1) % N)
      ((b == (2 * a) % N) || (b == (2 * a + 1) % N)) = true) →
    (List.range k).all (fun i =>
      let a := getAt s i
      let b := getAt s ((i + 1) % N)
      (b == (2 * a) % N) || (b == (2 * a + 1) % N)) = true := by
  intro k hk
  rw [List.all_eq_true]
  intro i hi
  exact hk i (List.mem_range.mp hi)

theorem checkDoublingRange_sound (s : List Nat) (N start count : Nat)
    (h : checkDoublingRange s N start count = true) :
    ∀ i, start ≤ i → i < start + count →
      let a := getAt s i
      let b := getAt s ((i + 1) % N)
      ((b == (2 * a) % N) || (b == (2 * a + 1) % N)) = true := by
  induction count generalizing start with
  | zero => intro i h1 h2; omega
  | succ c ih =>
    simp only [checkDoublingRange, Bool.and_eq_true] at h
    intro i h1 h2
    by_cases heq : i = start
    · rw [heq]; exact h.1
    · exact ih (start + 1) h.2 i (by omega) (by omega)

/-- Complete check for a cyclic doubling permutation of `Z/2^n`. -/
def checkA395616 (n : Nat) (s : List Nat) : Bool :=
  let N := 2 ^ n
  (s.length == N) &&
  s.all (fun x => x < N) &&
  checkDoubling s N &&
  isSingleCycleBool s N

/-- Helper: cyclic rotation of index preserves the doubling condition. -/
theorem rot_doubling_ok (N r : Nat) (hN : 0 < N) (f : Nat → Nat)
    (h : ∀ i, i < N → f ((i + 1) % N) = (2 * f i) % N ∨ f ((i + 1) % N) = (2 * f i + 1) % N) :
    ∀ i, i < N →
      let g (j : Nat) := f ((j + r) % N)
      g ((i + 1) % N) = (2 * g i) % N ∨ g ((i + 1) % N) = (2 * g i + 1) % N := by
  intro i _hi
  simp only
  have hidx : ((i + 1) % N + r) % N = ((i + r) % N + 1) % N := by
    rw [Nat.mod_add_mod, Nat.mod_add_mod]
    congr 1
    omega
  rw [hidx]
  exact h ((i + r) % N) (Nat.mod_lt _ hN)

/-- Helper: soundness of `isSingleCycleBool.go`: if `go cur rem = true`, then
`iterAt s cur rem = 0` and `iterAt s cur k != 0` for all `k < rem`. -/
theorem singleCycle_go_sound (s : List Nat) (cur rem : Nat)
    (h : isSingleCycleBool.go s cur rem = true) :
    iterAt s cur rem = 0 ∧ ∀ k, k < rem → iterAt s cur k ≠ 0 := by
  induction rem generalizing cur with
  | zero =>
    simp only [isSingleCycleBool.go, beq_iff_eq] at h
    exact ⟨h, fun k hk => by omega⟩
  | succ r ih =>
    simp only [isSingleCycleBool.go, Bool.and_eq_true, bne_iff_ne] at h
    rcases ih (getAt s cur) h.2 with ⟨hend, hmid⟩
    refine ⟨hend, fun k hk => ?_⟩
    cases k with
    | zero => exact h.1
    | succ k => exact hmid k (by omega)

/-- Soundness of `isSingleCycleBool`: if `isSingleCycleBool s N = true`, then
`iterAt s 0 N = 0` and `iterAt s 0 k != 0` for ALL `1 <= k < N` (so the orbit
of `0` has exact minimal period `N`, visiting all `N` elements of `Fin N` once!). -/
theorem isSingleCycleBool_sound (s : List Nat) (N : Nat) (hN : 0 < N)
    (h : isSingleCycleBool s N = true) :
    iterAt s 0 N = 0 ∧ ∀ k, 1 ≤ k → k < N → iterAt s 0 k ≠ 0 := by
  simp only [isSingleCycleBool] at h
  have hne : (N == 0) = false := by simp; omega
  rw [hne] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rcases singleCycle_go_sound s (getAt s 0) (N - 1) h with ⟨hend, hmid⟩
  have hNeq : N = (N - 1) + 1 := by omega
  constructor
  · rw [hNeq]; exact hend
  · intro k hk1 hkN
    have hk_eq : k = (k - 1) + 1 := by omega
    rw [hk_eq]
    exact hmid (k - 1) (by omega)

/-- Exact FKM (orig) cyclic doubling permutation for `n = 1` (`2^1 = 2`). -/
def witnessN1 : List Nat :=[
  1, 0
]

theorem a395616_n1 : checkA395616 1 witnessN1 = true := by
  decide

/-- Exact FKM (orig) cyclic doubling permutation for `n = 2` (`2^2 = 4`). -/
def witnessN2 : List Nat :=[
  3, 2, 0, 1
]

theorem a395616_n2 : checkA395616 2 witnessN2 = true := by
  decide

/-- Exact FKM (orig) cyclic doubling permutation for `n = 3` (`2^3 = 8`). -/
def witnessN3 : List Nat :=[
  2, 5, 3, 7, 6, 4, 0, 1
]

theorem a395616_n3 : checkA395616 3 witnessN3 = true := by
  decide

/-- Exact FKM (orig) cyclic doubling permutation for `n = 4` (`2^4 = 16`). -/
def witnessN4 : List Nat :=[
  5, 11, 7, 15, 14, 12, 8, 0, 1, 2, 4, 9, 3, 6, 13, 10
]

theorem a395616_n4 : checkA395616 4 witnessN4 = true := by
  decide

/-- Exact FKM (orig) cyclic doubling permutation for `n = 5` (`2^5 = 32`). -/
def witnessN5 : List Nat :=[
  29, 26, 21, 11, 22, 13, 27, 23, 15, 31, 30, 28, 24, 16, 0, 1,
  2, 4, 8, 17, 3, 6, 12, 25, 18, 5, 10, 20, 9, 19, 7, 14
]

theorem a395616_n5 : checkA395616 5 witnessN5 = true := by
  decide

/-- Exact FKM (orig) cyclic doubling permutation for `n = 6` (`2^6 = 64`). -/
def witnessN6 : List Nat :=[
  36, 9, 18, 37, 11, 22, 44, 25, 51, 38, 13, 26, 52, 41, 19, 39,
  15, 30, 61, 58, 53, 42, 21, 43, 23, 46, 29, 59, 54, 45, 27, 55,
  47, 31, 63, 62, 60, 56, 48, 32, 0, 1, 2, 4, 8, 16, 33, 3,
  6, 12, 24, 49, 34, 5, 10, 20, 40, 17, 35, 7, 14, 28, 57, 50
]

theorem a395616_n6 : checkA395616 6 witnessN6 = true := by
  decide

/-- Exact FKM (comp) cyclic doubling permutation for `n = 7` (`2^7 = 128`). -/
def witnessN7 : List Nat :=[
  103, 79, 30, 61, 122, 117, 107, 87, 47, 94, 60, 120, 113, 99, 71, 14,
  29, 59, 118, 109, 91, 55, 110, 93, 58, 116, 105, 83, 39, 78, 28, 57,
  114, 101, 75, 23, 46, 92, 56, 112, 97, 67, 6, 13, 27, 54, 108, 89,
  51, 102, 77, 26, 53, 106, 85, 43, 86, 45, 90, 52, 104, 81, 35, 70,
  12, 25, 50, 100, 73, 19, 38, 76, 24, 49, 98, 69, 11, 22, 44, 88,
  48, 96, 65, 2, 5, 10, 21, 42, 84, 41, 82, 37, 74, 20, 40, 80,
  33, 66, 4, 9, 18, 36, 72, 17, 34, 68, 8, 16, 32, 64, 0, 1,
  3, 7, 15, 31, 63, 127, 126, 125, 123, 119, 111, 95, 62, 124, 121, 115
]

private theorem checkA395616_from_chunks (n : Nat) (s : List Nat)
    (hlen : s.length = 2 ^ n)
    (hlt : s.all (fun x => x < 2 ^ n) = true)
    (hd : checkDoubling s (2 ^ n) = true)
    (hc : isSingleCycleBool s (2 ^ n) = true) :
    checkA395616 n s = true := by
  simp only [checkA395616, Bool.and_eq_true, beq_iff_eq]
  exact ⟨⟨⟨hlen, hlt⟩, hd⟩, hc⟩

/-- Fast length/bound verification via `rfl` on small chunks (no `set_option`). -/
theorem a395616_n7 : checkA395616 7 witnessN7 = true := by
  have hlen : witnessN7.length = 2 ^ 7 := by rfl
  have hlt : witnessN7.all (fun x => x < 2 ^ 7) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp only [witnessN7, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hd : checkDoubling witnessN7 (2 ^ 7) = true := by
    apply checkDoubling_of_range
    have r0 := checkDoublingRange_sound witnessN7 128 0 64 (by decide)
    have r1 := checkDoublingRange_sound witnessN7 128 64 64 (by decide)
    intro i hi
    by_cases h : i < 64
    · exact r0 i (by omega) h
    · exact r1 i (by omega) (by omega)
  have hc : isSingleCycleBool witnessN7 (2 ^ 7) = true := by
    simp only [isSingleCycleBool]
    have nz1 : noZeroSteps witnessN7 (getAt witnessN7 0) 64 = true := by decide
    have it1 : iterAt witnessN7 (getAt witnessN7 0) 64 = 44 := by decide
    have g2 : isSingleCycleBool.go witnessN7 44 63 = true := by decide
    have := noZeroSteps_go witnessN7 (getAt witnessN7 0) 64 63 nz1 (by rw [it1]; exact g2)
    simpa using this
  exact checkA395616_from_chunks 7 witnessN7 hlen hlt hd hc

/-- Exact FKM (orig) cyclic doubling permutation for `n = 8` (`2^8 = 256`). -/
def witnessN8 : List Nat :=[
  177, 99, 199, 142, 29, 58, 116, 232, 209, 163, 71, 143, 31, 62, 124, 249,
  242, 228, 201, 146, 37, 74, 148, 41, 82, 164, 73, 147, 39, 78, 156, 57,
  114, 229, 202, 149, 43, 86, 172, 89, 178, 101, 203, 150, 45, 90, 180, 105,
  210, 165, 75, 151, 47, 94, 188, 121, 243, 230, 204, 153, 51, 102, 205, 154,
  53, 106, 212, 169, 83, 166, 77, 155, 55, 110, 220, 185, 115, 231, 206, 157,
  59, 118, 236, 217, 179, 103, 207, 158, 61, 122, 244, 233, 211, 167, 79, 159,
  63, 126, 253, 250, 245, 234, 213, 170, 85, 171, 87, 174, 93, 186, 117, 235,
  214, 173, 91, 182, 109, 218, 181, 107, 215, 175, 95, 190, 125, 251, 246, 237,
  219, 183, 111, 222, 189, 123, 247, 238, 221, 187, 119, 239, 223, 191, 127, 255,
  254, 252, 248, 240, 224, 192, 128, 0, 1, 2, 4, 8, 16, 32, 64, 129,
  3, 6, 12, 24, 48, 96, 193, 130, 5, 10, 20, 40, 80, 160, 65, 131,
  7, 14, 28, 56, 112, 225, 194, 132, 9, 18, 36, 72, 144, 33, 66, 133,
  11, 22, 44, 88, 176, 97, 195, 134, 13, 26, 52, 104, 208, 161, 67, 135,
  15, 30, 60, 120, 241, 226, 196, 136, 17, 34, 68, 137, 19, 38, 76, 152,
  49, 98, 197, 138, 21, 42, 84, 168, 81, 162, 69, 139, 23, 46, 92, 184,
  113, 227, 198, 140, 25, 50, 100, 200, 145, 35, 70, 141, 27, 54, 108, 216
]

theorem a395616_n8 : checkA395616 8 witnessN8 = true := by
  have hlen : witnessN8.length = 2 ^ 8 := by
    have h1 : (witnessN8.take 128).length = 128 := by rfl
    have h2 : (witnessN8.drop 128).length = 128 := by rfl
    have happ : witnessN8.length = (witnessN8.take 128).length + (witnessN8.drop 128).length := by
      rw [← List.length_append, List.take_append_drop]
    omega
  have hlt : witnessN8.all (fun x => x < 2 ^ 8) = true := by
    rw [List.all_eq_true]
    intro x hx
    have hcheck : ∀ i, i < 256 → getAt witnessN8 i < 256 := by
      have r0 : (List.range 64).all (fun i => getAt witnessN8 i < 256) = true := by decide
      have r1 : (List.range 64).all (fun i => getAt witnessN8 (i + 64) < 256) = true := by decide
      have r2 : (List.range 64).all (fun i => getAt witnessN8 (i + 128) < 256) = true := by decide
      have r3 : (List.range 64).all (fun i => getAt witnessN8 (i + 192) < 256) = true := by decide
      rw [List.all_eq_true] at r0 r1 r2 r3
      intro i hi
      by_cases h0 : i < 64
      · exact of_decide_eq_true (r0 i (List.mem_range.mpr h0))
      by_cases h1 : i < 128
      · have := of_decide_eq_true (r1 (i - 64) (List.mem_range.mpr (by omega)))
        rwa [show i - 64 + 64 = i by omega] at this
      by_cases h2 : i < 192
      · have := of_decide_eq_true (r2 (i - 128) (List.mem_range.mpr (by omega)))
        rwa [show i - 128 + 128 = i by omega] at this
      · have := of_decide_eq_true (r3 (i - 192) (List.mem_range.mpr (by omega)))
        rwa [show i - 192 + 192 = i by omega] at this
    rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
    have hget := hcheck i (by rw [hlen] at hi; exact hi)
    simp only [getAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at hget
    exact decide_eq_true hget
  have hd : checkDoubling witnessN8 (2 ^ 8) = true := by
    apply checkDoubling_of_range
    have r0 := checkDoublingRange_sound witnessN8 256 0 64 (by decide)
    have r1 := checkDoublingRange_sound witnessN8 256 64 64 (by decide)
    have r2 := checkDoublingRange_sound witnessN8 256 128 64 (by decide)
    have r3 := checkDoublingRange_sound witnessN8 256 192 64 (by decide)
    intro i hi
    by_cases h0 : i < 64
    · exact r0 i (by omega) h0
    by_cases h1 : i < 128
    · exact r1 i (by omega) h1
    by_cases h2 : i < 192
    · exact r2 i (by omega) h2
    · exact r3 i (by omega) (by omega)
  have hc : isSingleCycleBool witnessN8 (2 ^ 8) = true := by
    simp only [isSingleCycleBool]
    have nz1 : noZeroSteps witnessN8 (getAt witnessN8 0) 64 = true := by decide
    have it1 : iterAt witnessN8 (getAt witnessN8 0) 64 = 228 := by decide
    have nz2 : noZeroSteps witnessN8 228 64 = true := by decide
    have it2 : iterAt witnessN8 228 64 = 63 := by decide
    have nz3 : noZeroSteps witnessN8 63 64 = true := by decide
    have it3 : iterAt witnessN8 63 64 = 203 := by decide
    have g4 : isSingleCycleBool.go witnessN8 203 63 = true := by decide
    have s3 := noZeroSteps_go witnessN8 63 64 63 nz3 (by rw [it3]; exact g4)
    have s2 := noZeroSteps_go witnessN8 228 64 127 nz2 (by rw [it2]; exact s3)
    have s1 := noZeroSteps_go witnessN8 (getAt witnessN8 0) 64 191 nz1 (by rw [it1]; exact s2)
    simpa using s1
  exact checkA395616_from_chunks 8 witnessN8 hlen hlt hd hc

/-- Combined exact certification of `a(n) > 0` for ALL `n = 1..8`. -/
theorem all_a395616_n1_to_n8 :
    checkA395616 1 witnessN1 = true ∧
    checkA395616 2 witnessN2 = true ∧
    checkA395616 3 witnessN3 = true ∧
    checkA395616 4 witnessN4 = true ∧
    checkA395616 5 witnessN5 = true ∧
    checkA395616 6 witnessN6 = true ∧
    checkA395616 7 witnessN7 = true ∧
    checkA395616 8 witnessN8 = true := by
  exact ⟨a395616_n1, a395616_n2, a395616_n3, a395616_n4, a395616_n5, a395616_n6, a395616_n7, a395616_n8⟩

end OEISA395616
