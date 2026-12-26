import Target

namespace Juggler

def Ends (x : Nat) := ∃ steps, oeis383135_hits x steps

def Drops (bound x : Nat) :=
  (∀ y, 0 < y → y < bound → Ends y) → Ends x

theorem next {x y : Nat} (step : oeis383135_step x y) (after : Ends y) : Ends x := by
  obtain ⟨steps, trace⟩ := after
  exact ⟨steps + 1, y, step, trace⟩

def refineRoot (r : Nat) : Nat → Nat → Nat
  | 0, guess => guess
  | fuel + 1, guess =>
    let newGuess := (2 * guess + r / (guess * guess)) / 3
    if newGuess < guess then refineRoot r fuel newGuess else guess


theorem existsCubeBounds (r : Nat) : ∃ y : Nat, y ^ 3 ≤ r ∧ r < (y + 1) ^ 3 := by
  induction r with
  | zero =>
    exact ⟨0, by decide, by decide⟩
  | succ r ih =>
    obtain ⟨y, lower, upper⟩ := ih
    by_cases smaller : r + 1 < (y + 1) ^ 3
    · exact ⟨y, by omega, smaller⟩
    · have eq : r + 1 = (y + 1) ^ 3 := by omega
      refine ⟨y + 1, by omega, ?_⟩
      rw [eq]
      exact Nat.pow_lt_pow_left (by omega) (by decide)

theorem evenBelowCube {b x : Nat} (hx : 0 < x) (even : x % 2 = 0)
    (small : x < b ^ 3) : Drops b x := by
  obtain ⟨y, lower, upper⟩ := existsCubeBounds x
  have ypos : 0 < y := by
    cases y with
    | zero => simp at upper; omega
    | succ y => omega
  have ylt : y < b := by
    by_cases hy : y < b
    · exact hy
    · have hbcube : b ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left (by omega) _
      omega
  intro previous
  apply next _ (previous y ypos ylt)
  simpa [oeis383135_step, even] using And.intro lower upper

def upperExponent (r : Nat) : Nat → Nat → Nat
  | 0, upper => upper
  | fuel + 1, upper =>
    if r < 2 ^ (3 * upper) then upper else upperExponent r fuel (2 * upper)

def narrowExponent (r : Nat) : Nat → Nat → Nat → Nat
  | 0, _, upper => upper
  | fuel + 1, lower, upper =>
    if upper ≤ lower + 1 then upper
    else
      let middle := (lower + upper) / 2
      if r < 2 ^ (3 * middle) then narrowExponent r fuel lower middle
      else narrowExponent r fuel middle upper

def cubeCandidate (r : Nat) : Nat :=
  let bound := upperExponent r 12 16
  let seed := 2 ^ narrowExponent r 16 0 bound
  refineRoot r 32 seed

def check (b bcube : Nat) : Nat → Nat → Bool
  | 0, x => decide (0 < x ∧ x < b)
  | t + 1, x =>
      if x < b then decide (0 < x)
      else if x % 2 = 0 ∧ x < bcube then decide (0 < x)
      else
        let r := if x % 2 = 0 then x else x ^ 4
        let y := cubeCandidate r
        decide (y ^ 3 ≤ r ∧ r < (y+1) ^ 3) && check b bcube t y

theorem checkSound (b t x : Nat) (checked : check b (b ^ 3) t x = true) : Drops b x := by
  induction t generalizing x with
  | zero =>
    simp [check] at checked
    exact fun previous => previous x checked.1 checked.2
  | succ t ih =>
    rw [check] at checked
    split at checked
    · exact fun previous => previous x (of_decide_eq_true checked) (by assumption)
    · split at checked
      · rename_i evenBound
        exact evenBelowCube (of_decide_eq_true checked) evenBound.1 evenBound.2
      · obtain ⟨transition, rest⟩ := Bool.and_eq_true _ _ |>.mp checked
        have valid := of_decide_eq_true transition
        exact fun previous => next valid (ih _ rest previous)

def oddBlock : Nat → Nat → Bool
  | 0, i =>
      let x := 2 * i + 1
      check x (x ^ 3) 128 x
  | d + 1, i => oddBlock d i && oddBlock d (i + 2 ^ d)

theorem oddBlockSound (d offset : Nat) (checked : oddBlock d offset = true) :
    ∀ i, offset ≤ i → i < offset + 2 ^ d → Drops (2*i+1) (2*i+1) := by
  induction d generalizing offset with
  | zero =>
    intro i lo hi
    have eq : i = offset := by simp at hi; omega
    subst i
    exact checkSound _ 128 _ checked
  | succ d ih =>
    simp only [oddBlock, Bool.and_eq_true] at checked
    intro i lo hi
    rw [Nat.pow_succ] at hi
    by_cases left : i < offset + 2 ^ d
    · exact ih offset checked.1 i lo left
    · exact ih _ checked.2 i (by omega) (by omega)

theorem concludeOdd
    (covered : ∀ i : Nat, 1 ≤ i → i ≤ 3946240 → Drops (2*i+1) (2*i+1)) :
    ∀ x : Nat, 1 ≤ x → x ≤ 7892481 → Ends x := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro positive bounded
    by_cases seed : x = 1
    · exact ⟨0, seed⟩
    · have prev : ∀ y, 0 < y → y < x → Ends y := by
        intro y ypos ylt
        exact ih y ylt ypos (by omega)
      by_cases even : x % 2 = 0
      · have grows : x < x ^ 3 := by
          have large : 2 ≤ x := by omega
          have bound : x * 2 ≤ x * x := Nat.mul_le_mul_left _ large
          have lift : x * x ≤ x * x * x := by
            simpa using Nat.mul_le_mul_left (x * x) positive
          rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
          omega
        exact evenBelowCube positive even grows prev
      · have form : x = 2 * (x / 2) + 1 := by omega
        have descent := covered (x / 2) (by omega) (by omega)
        rw [← form] at descent
        exact descent prev


end Juggler
