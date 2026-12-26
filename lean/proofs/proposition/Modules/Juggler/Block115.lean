import Juggler.Descent

namespace Juggler.Block115

private theorem checked1 : oddBlock 11 942081 = true := by decide +kernel
private theorem checked2 : oddBlock 11 944129 = true := by decide +kernel
private theorem checked3 : oddBlock 11 946177 = true := by decide +kernel
private theorem checked4 : oddBlock 11 948225 = true := by decide +kernel

theorem covered (i : Nat) (lo : 942081 ≤ i) (hi : i < 950273) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 946177
  ·
    by_cases cut1_2 : i < 944129
    ·
      exact oddBlockSound 11 942081 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 944129 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 948225
    ·
      exact oddBlockSound 11 946177 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 948225 checked4 i (by omega) (by omega)

end Juggler.Block115
