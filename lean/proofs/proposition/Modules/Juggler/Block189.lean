import Juggler.Descent

namespace Juggler.Block189

private theorem checked1 : oddBlock 11 1548289 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1550337 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1552385 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1554433 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1548289 ≤ i) (hi : i < 1556481) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1552385
  ·
    by_cases cut1_2 : i < 1550337
    ·
      exact oddBlockSound 11 1548289 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1550337 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1554433
    ·
      exact oddBlockSound 11 1552385 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1554433 checked4 i (by omega) (by omega)

end Juggler.Block189
