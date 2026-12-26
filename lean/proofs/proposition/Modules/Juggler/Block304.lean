import Juggler.Descent

namespace Juggler.Block304

private theorem checked1 : oddBlock 11 2490369 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2492417 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2494465 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2496513 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2490369 ≤ i) (hi : i < 2498561) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2494465
  ·
    by_cases cut1_2 : i < 2492417
    ·
      exact oddBlockSound 11 2490369 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2492417 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2496513
    ·
      exact oddBlockSound 11 2494465 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2496513 checked4 i (by omega) (by omega)

end Juggler.Block304
