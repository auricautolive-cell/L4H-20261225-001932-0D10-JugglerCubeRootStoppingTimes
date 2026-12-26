import Juggler.Descent

namespace Juggler.Block294

private theorem checked1 : oddBlock 11 2408449 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2410497 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2412545 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2414593 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2408449 ≤ i) (hi : i < 2416641) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2412545
  ·
    by_cases cut1_2 : i < 2410497
    ·
      exact oddBlockSound 11 2408449 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2410497 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2414593
    ·
      exact oddBlockSound 11 2412545 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2414593 checked4 i (by omega) (by omega)

end Juggler.Block294
