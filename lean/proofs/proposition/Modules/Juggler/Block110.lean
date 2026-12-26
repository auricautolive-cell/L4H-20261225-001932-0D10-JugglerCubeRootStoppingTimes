import Juggler.Descent

namespace Juggler.Block110

private theorem checked1 : oddBlock 11 901121 = true := by decide +kernel
private theorem checked2 : oddBlock 11 903169 = true := by decide +kernel
private theorem checked3 : oddBlock 11 905217 = true := by decide +kernel
private theorem checked4 : oddBlock 11 907265 = true := by decide +kernel

theorem covered (i : Nat) (lo : 901121 ≤ i) (hi : i < 909313) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 905217
  ·
    by_cases cut1_2 : i < 903169
    ·
      exact oddBlockSound 11 901121 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 903169 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 907265
    ·
      exact oddBlockSound 11 905217 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 907265 checked4 i (by omega) (by omega)

end Juggler.Block110
