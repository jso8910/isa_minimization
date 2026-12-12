; Side conditions (e.g. flag liveness) are checked by the Rust selector.
; A satisfying assignment would refute an algebraic substitution.
(set-logic QF_BV)
(declare-const x (_ BitVec 32))
(declare-const y (_ BitVec 32))
(declare-const z (_ BitVec 32))
(declare-const c (_ BitVec 1))
(define-fun ext ((a (_ BitVec 32))) (_ BitVec 33) ((_ zero_extend 1) a))
(define-fun addc ((a (_ BitVec 32)) (b (_ BitVec 32))) (_ BitVec 33)
  (bvadd (ext a) (ext b) ((_ zero_extend 32) c)))
; One iteration of the wide software multiplication loop maintains
; accumulator + multiplicand * multiplier, modulo 2^64.
(declare-const acc (_ BitVec 64))
(declare-const a (_ BitVec 64))
(define-fun m () (_ BitVec 64) ((_ zero_extend 32) y))
(define-fun partial () (_ BitVec 64)
 (ite (= ((_ extract 0 0) y) #b1) a #x0000000000000000))
; Use distributivity with the bit decomposition. Keep this proof linear
; by abstracting the product of a and the remaining upper bits.
(declare-const rest (_ BitVec 64))
(assert (or
  (distinct (bvand x y) (bvand x (bvnot (bvnot y))))
  (distinct (bvadd x y) (bvsub x (bvneg y)))
  (distinct (addc x y) (addc y x))
  (distinct (bvmul x y) (bvmul y x))
  (distinct (bvor x y) (bvor y x))
  (distinct (bvxor x y) (bvxor y x))
  (distinct (bvadd (bvshl x #x00000001) #x00000001) (bvneg (bvnot (bvadd x x))))
  (distinct m (bvadd (bvand m #x0000000000000001)
                 (bvshl (bvlshr m #x0000000000000001) #x0000000000000001)))
  (distinct (bvadd acc partial (bvadd rest rest))
            (bvadd (bvadd acc partial) (bvshl rest #x0000000000000001)))
  (distinct (bvadd (bvshl x #x00000001) (bvshl y #x00000001))
            (bvshl (bvadd x y) #x00000001))))
(check-sat)
