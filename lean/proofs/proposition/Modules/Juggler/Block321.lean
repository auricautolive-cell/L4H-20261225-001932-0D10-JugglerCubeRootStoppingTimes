import Juggler.Descent

namespace Juggler.Block321

private theorem checked1 : oddBlock 11 2629633 = true := by decide +kernel
private theorem checked2 : oddBlock 11 2631681 = true := by decide +kernel
private theorem checked3 : oddBlock 11 2633729 = true := by decide +kernel
private theorem checked4 : oddBlock 11 2635777 = true := by decide +kernel

theorem covered (i : Nat) (lo : 2629633 ≤ i) (hi : i < 2637825) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 2633729
  ·
    by_cases cut1_2 : i < 2631681
    ·
      exact oddBlockSound 11 2629633 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2631681 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 2635777
    ·
      exact oddBlockSound 11 2633729 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 2635777 checked4 i (by omega) (by omega)

end Juggler.Block321
