import Juggler.Descent

namespace Juggler.Block218

private theorem checked1 : oddBlock 11 1785857 = true := by decide +kernel
private theorem checked2 : oddBlock 11 1787905 = true := by decide +kernel
private theorem checked3 : oddBlock 11 1789953 = true := by decide +kernel
private theorem checked4 : oddBlock 11 1792001 = true := by decide +kernel

theorem covered (i : Nat) (lo : 1785857 ≤ i) (hi : i < 1794049) : Drops (2*i+1) (2*i+1) := by
  by_cases cut1_4 : i < 1789953
  ·
    by_cases cut1_2 : i < 1787905
    ·
      exact oddBlockSound 11 1785857 checked1 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1787905 checked2 i (by omega) (by omega)
  ·
    by_cases cut3_4 : i < 1792001
    ·
      exact oddBlockSound 11 1789953 checked3 i (by omega) (by omega)
    ·
      exact oddBlockSound 11 1792001 checked4 i (by omega) (by omega)

end Juggler.Block218
