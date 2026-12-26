import Juggler.Descent

namespace Juggler.Block314

private theorem checked1 : oddBlock 11 2572289 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2574337 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2576385 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2578433 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2572289 ≤ i) (hi : i < 2580481) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2576385
  ·
    by_cases cut1_2 : i < 2574337
    ·
      exact oddBlockSound 11 2572289 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2574337 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2578433
    ·
      exact oddBlockSound 11 2576385 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2578433 checked4 i (by omega) (by omega)

end Juggler.Block314
