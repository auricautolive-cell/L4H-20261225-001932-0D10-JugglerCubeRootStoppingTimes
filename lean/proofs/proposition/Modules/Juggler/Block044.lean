import Juggler.Descent

namespace Juggler.Block044

private theorem checked1 : oddBlock 11 360449 = true := by decide +kernel
private theorem checked2 : oddBlock 11 362497 = true := by decide +kernel
private theorem checked3 : oddBlock 11 364545 = true := by decide +kernel
private theorem checked4 : oddBlock 11 366593 = true := by decide +kernel

theorem covered (i : Nat) (lo : 360449 ≤ i) (hi : i < 368641) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 364545
  ·
    by_cases cut1_2 : i < 362497
    ·
      exact oddBlockSound 11 360449 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 362497 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 366593
    ·
      exact oddBlockSound 11 364545 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 366593 checked4 i (by omega) (by omega)

end Juggler.Block044
