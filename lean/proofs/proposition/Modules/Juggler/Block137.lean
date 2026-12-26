import Juggler.Descent

namespace Juggler.Block137

private theorem checked1 : oddBlock 11 1122305 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1124353 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1126401 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1128449 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1122305 ≤ i) (hi : i < 1130497) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1126401
  ·
    by_cases cut1_2 : i < 1124353
    ·
      exact oddBlockSound 11 1122305 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1124353 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1128449
    ·
      exact oddBlockSound 11 1126401 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1128449 checked4 i (by omega) (by omega)

end Juggler.Block137
