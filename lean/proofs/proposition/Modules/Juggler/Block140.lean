import Juggler.Descent

namespace Juggler.Block140

private theorem checked1 : oddBlock 11 1146881 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1148929 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1150977 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1153025 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1146881 ≤ i) (hi : i < 1155073) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1150977
  ·
    by_cases cut1_2 : i < 1148929
    ·
      exact oddBlockSound 11 1146881 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1148929 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1153025
    ·
      exact oddBlockSound 11 1150977 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1153025 checked4 i (by omega) (by omega)

end Juggler.Block140
