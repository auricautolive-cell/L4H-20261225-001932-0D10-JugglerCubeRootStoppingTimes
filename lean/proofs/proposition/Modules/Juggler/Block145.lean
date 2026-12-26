import Juggler.Descent

namespace Juggler.Block145

private theorem checked1 : oddBlock 11 1187841 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1189889 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1191937 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1193985 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1187841 ≤ i) (hi : i < 1196033) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1191937
  ·
    by_cases cut1_2 : i < 1189889
    ·
      exact oddBlockSound 11 1187841 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1189889 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1193985
    ·
      exact oddBlockSound 11 1191937 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1193985 checked4 i (by omega) (by omega)

end Juggler.Block145
