import Juggler.Descent

namespace Juggler.Block198

private theorem checked1 : oddBlock 11 1622017 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1624065 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1626113 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1628161 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1622017 ≤ i) (hi : i < 1630209) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1626113
  ·
    by_cases cut1_2 : i < 1624065
    ·
      exact oddBlockSound 11 1622017 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1624065 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1628161
    ·
      exact oddBlockSound 11 1626113 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1628161 checked4 i (by omega) (by omega)

end Juggler.Block198
