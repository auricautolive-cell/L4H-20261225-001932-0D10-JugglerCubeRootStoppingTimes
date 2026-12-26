import Juggler.Descent

namespace Juggler.Block241

private theorem checked1 : oddBlock 11 1974273 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1976321 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1978369 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1980417 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1974273 ≤ i) (hi : i < 1982465) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1978369
  ·
    by_cases cut1_2 : i < 1976321
    ·
      exact oddBlockSound 11 1974273 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1976321 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1980417
    ·
      exact oddBlockSound 11 1978369 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1980417 checked4 i (by omega) (by omega)

end Juggler.Block241
