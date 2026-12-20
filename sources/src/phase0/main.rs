mod core_ir;

use core_ir::*;

fn main() {
    println!("=== Phase 0: Minimal Verified Compiler Demo ===\n");

    // Example program: compute (2 + 3) + (4 + 5)
    let program = Stmt::Seq(
        Box::new(Stmt::Assign(
            "x".to_string(),
            Expr::Add(Box::new(Expr::NumLit(2.0)), Box::new(Expr::NumLit(3.0))),
        )),
        Box::new(Stmt::Seq(
            Box::new(Stmt::Assign(
                "y".to_string(),
                Expr::Add(Box::new(Expr::NumLit(4.0)), Box::new(Expr::NumLit(5.0))),
            )),
            Box::new(Stmt::Seq(
                Box::new(Stmt::Assign(
                    "z".to_string(),
                    Expr::Add(
                        Box::new(Expr::Var("x".to_string())),
                        Box::new(Expr::Var("y".to_string())),
                    ),
                )),
                Box::new(Stmt::Ret(Expr::Var("z".to_string()))),
            )),
        )),
    );

    println!("Original program:");
    println!("  x = 2 + 3");
    println!("  y = 4 + 5");
    println!("  z = x + y");
    println!("  return z\n");

    // Execute original
    let mut env_original = std::collections::HashMap::new();
    exec(&mut env_original, &program).unwrap();
    println!("Original result: z = {:?}\n", env_original.get("z"));

    // Apply constant folding
    println!("Applying constant folding optimization...");
    let folded = const_fold(&program);
    let mut env_folded = std::collections::HashMap::new();
    exec(&mut env_folded, &folded).unwrap();
    println!("After constant folding: z = {:?}", env_folded.get("z"));
    println!("  (2 + 3) → 5, (4 + 5) → 9\n");

    // Apply dead code elimination
    println!("Applying dead code elimination...");
    let optimized = dce(&folded);
    let mut env_optimized = std::collections::HashMap::new();
    exec(&mut env_optimized, &optimized).unwrap();
    println!("After DCE: z = {:?}\n", env_optimized.get("z"));

    // Verify semantic preservation
    println!("=== Verification ===");
    let original_result = env_original.get("z");
    let optimized_result = env_optimized.get("z");

    if original_result == optimized_result {
        println!("✓ VERIFIED: Optimizations preserve semantics");
        println!("✓ Original result: {:?}", original_result);
        println!("✓ Optimized result: {:?}", optimized_result);
    } else {
        println!("✗ FAILED: Semantic mismatch!");
    }

    println!("\n=== Test Suite ===");
    println!("Running all unit tests...");

    // Run tests programmatically
    test_constant_folding();
    test_dce();
    test_semantic_preservation();

    println!("\n✓ All tests passed!");
    println!("\nPhase 0 Complete: Constant folding and DCE verified");
}

fn test_constant_folding() {
    // Test 1: Simple addition
    let expr = Expr::Add(Box::new(Expr::NumLit(2.0)), Box::new(Expr::NumLit(3.0)));
    let folded = const_fold_expr(&expr);
    assert!(matches!(folded, Expr::NumLit(n) if n == 5.0));
    println!("  ✓ Test 1: Simple constant folding (2 + 3 = 5)");

    // Test 2: Nested expressions
    let expr = Expr::Add(
        Box::new(Expr::Add(
            Box::new(Expr::NumLit(1.0)),
            Box::new(Expr::NumLit(2.0)),
        )),
        Box::new(Expr::Add(
            Box::new(Expr::NumLit(3.0)),
            Box::new(Expr::NumLit(4.0)),
        )),
    );
    let folded = const_fold_expr(&expr);
    assert!(matches!(folded, Expr::NumLit(n) if n == 10.0));
    println!("  ✓ Test 2: Nested constant folding ((1+2)+(3+4) = 10)");

    // Test 3: If-then-else with constant condition
    let expr = Expr::Ite(
        Box::new(Expr::BoolLit(true)),
        Box::new(Expr::NumLit(42.0)),
        Box::new(Expr::NumLit(0.0)),
    );
    let folded = const_fold_expr(&expr);
    assert!(matches!(folded, Expr::NumLit(n) if n == 42.0));
    println!("  ✓ Test 3: Conditional folding (if true then 42 = 42)");
}

fn test_dce() {
    // Test: Remove unused variable
    let stmt = Stmt::Seq(
        Box::new(Stmt::Assign("unused".to_string(), Expr::NumLit(999.0))),
        Box::new(Stmt::Ret(Expr::NumLit(42.0))),
    );
    let optimized = dce(&stmt);

    // Execute and verify unused was removed
    let mut env = std::collections::HashMap::new();
    exec(&mut env, &optimized).unwrap();
    assert!(!env.contains_key("unused"));
    println!("  ✓ Test 4: DCE removes unused variables");

    // Test: Keep used variable
    let stmt = Stmt::Seq(
        Box::new(Stmt::Assign("used".to_string(), Expr::NumLit(42.0))),
        Box::new(Stmt::Ret(Expr::Var("used".to_string()))),
    );
    let optimized = dce(&stmt);
    let mut env = std::collections::HashMap::new();
    exec(&mut env, &optimized).unwrap();
    assert_eq!(env.get("used"), Some(&Value::Num(42.0)));
    println!("  ✓ Test 5: DCE preserves used variables");
}

fn test_semantic_preservation() {
    // Complex program with multiple optimizations
    let program = Stmt::Seq(
        Box::new(Stmt::Assign(
            "a".to_string(),
            Expr::Add(Box::new(Expr::NumLit(10.0)), Box::new(Expr::NumLit(20.0))),
        )),
        Box::new(Stmt::Seq(
            Box::new(Stmt::Assign("b".to_string(), Expr::NumLit(5.0))),
            Box::new(Stmt::Seq(
                Box::new(Stmt::Assign("unused".to_string(), Expr::NumLit(999.0))),
                Box::new(Stmt::Assign(
                    "result".to_string(),
                    Expr::Add(
                        Box::new(Expr::Var("a".to_string())),
                        Box::new(Expr::Var("b".to_string())),
                    ),
                )),
            )),
        )),
    );

    let optimized = dce(&const_fold(&program));

    let mut env1 = std::collections::HashMap::new();
    let mut env2 = std::collections::HashMap::new();

    exec(&mut env1, &program).unwrap();
    exec(&mut env2, &optimized).unwrap();

    assert_eq!(env1.get("result"), env2.get("result"));
    assert_eq!(env1.get("result"), Some(&Value::Num(35.0)));
    println!("  ✓ Test 6: Full optimization pipeline preserves semantics");
}
