import Juggler.Descent

namespace Juggler.Block144

private theorem checked1 : oddBlock 11 1179649 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1181697 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1183745 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1185793 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1179649 ≤ i) (hi : i < 1187841) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1183745
  ·
    by_cases cut1_2 : i < 1181697
    ·
      exact oddBlockSound 11 1179649 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1181697 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1185793
    ·
      exact oddBlockSound 11 1183745 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1185793 checked4 i (by omega) (by omega)

end Juggler.Block144
