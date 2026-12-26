import Juggler.Descent

namespace Juggler.Block206

private theorem checked1 : oddBlock 11 1687553 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1689601 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1691649 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1693697 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1687553 ≤ i) (hi : i < 1695745) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1691649
  ·
    by_cases cut1_2 : i < 1689601
    ·
      exact oddBlockSound 11 1687553 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1689601 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1693697
    ·
      exact oddBlockSound 11 1691649 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1693697 checked4 i (by omega) (by omega)

end Juggler.Block206
