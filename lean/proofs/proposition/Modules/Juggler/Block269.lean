import Juggler.Descent

namespace Juggler.Block269

private theorem checked1 : oddBlock 11 2203649 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2205697 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2207745 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2209793 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2203649 ≤ i) (hi : i < 2211841) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2207745
  ·
    by_cases cut1_2 : i < 2205697
    ·
      exact oddBlockSound 11 2203649 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2205697 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2209793
    ·
      exact oddBlockSound 11 2207745 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2209793 checked4 i (by omega) (by omega)

end Juggler.Block269
