import Juggler.Descent

namespace Juggler.Block212

private theorem checked1 : oddBlock 11 1736705 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1738753 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1740801 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1742849 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1736705 ≤ i) (hi : i < 1744897) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1740801
  ·
    by_cases cut1_2 : i < 1738753
    ·
      exact oddBlockSound 11 1736705 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1738753 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1742849
    ·
      exact oddBlockSound 11 1740801 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1742849 checked4 i (by omega) (by omega)

end Juggler.Block212
