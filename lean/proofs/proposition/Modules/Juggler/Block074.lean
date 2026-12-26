import Juggler.Descent

namespace Juggler.Block074

private theorem checked1 : oddBlock 11 606209 = true := by decide +kernel
private theorem checked2 : oddBlock 11 608257 = true := by decide +kernel
private theorem checked3 : oddBlock 11 610305 = true := by decide +kernel
private theorem checked4 : oddBlock 11 612353 = true := by decide +kernel

theorem covered (i : Nat) (lo : 606209 ≤ i) (hi : i < 614401) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 610305
  ·
    by_cases cut1_2 : i < 608257
    ·
      exact oddBlockSound 11 606209 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 608257 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 612353
    ·
      exact oddBlockSound 11 610305 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 612353 checked4 i (by omega) (by omega)

end Juggler.Block074
