import Juggler.Descent

namespace Juggler.Block120

private theorem checked1 : oddBlock 11 983041 = true := by decide +kernel
private theorem checked2 : oddBlock 11 985089 = true := by decide +kernel
private theorem checked3 : oddBlock 11 987137 = true := by decide +kernel
private theorem checked4 : oddBlock 11 989185 = true := by decide +kernel

theorem covered (i : Nat) (lo : 983041 ≤ i) (hi : i < 991233) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 987137
  ·
    by_cases cut1_2 : i < 985089
    ·
      exact oddBlockSound 11 983041 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 985089 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 989185
    ·
      exact oddBlockSound 11 987137 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 989185 checked4 i (by omega) (by omega)

end Juggler.Block120
