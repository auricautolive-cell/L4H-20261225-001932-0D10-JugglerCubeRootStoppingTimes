import Juggler.Descent

namespace Juggler.Block155

private theorem checked1 : oddBlock 11 1269761 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1271809 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1273857 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1275905 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1269761 ≤ i) (hi : i < 1277953) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1273857
  ·
    by_cases cut1_2 : i < 1271809
    ·
      exact oddBlockSound 11 1269761 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1271809 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1275905
    ·
      exact oddBlockSound 11 1273857 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1275905 checked4 i (by omega) (by omega)

end Juggler.Block155
