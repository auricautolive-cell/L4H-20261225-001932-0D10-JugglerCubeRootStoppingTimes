import Juggler.Descent

namespace Juggler.Block374

private theorem checked1 : oddBlock 11 3063809 = true := by decide +kernel
private theorem checked2 : oddBlock 11 3065857 = true := by decide +kernel
private theorem checked3 : oddBlock 11 3067905 = true := by decide +kernel
private theorem checked4 : oddBlock 11 3069953 = true := by decide +kernel

theorem covered (i : Nat) (lo : 3063809 ≤ i) (hi : i < 3072001) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 3067905
  ·
    by_cases cut1_2 : i < 3065857
    ·
      exact oddBlockSound 11 3063809 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3065857 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 3069953
    ·
      exact oddBlockSound 11 3067905 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 3069953 checked4 i (by omega) (by omega)

end Juggler.Block374
