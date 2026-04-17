const PREC = {
  call: 14,
  unary: 13,
  power: 12,
  multiplicative: 11,
  additive: 10,
  shift: 9,
  bit_and: 8,
  bit_xor: 7,
  bit_or: 6,
  compare: 5,
  equality: 4,
  logical_and: 3,
  logical_or: 2,
  cast: 1,
};

const commaSep1 = (rule) => seq(rule, repeat(seq(',', rule)), optional(','));

module.exports = grammar({
  name: 'talqor',

  extras: ($) => [
    /\s/,
    $.comment,
  ],

  word: ($) => $.identifier,

  conflicts: ($) => [
    [$.declaration, $.statement],
    [$.block, $.dict_literal],
    [$.qualified_name, $.expression],
    [$.expression, $.arrow_parameter],
    [$.qualified_name, $.expression, $.arrow_parameter],
    [$.parenthesized_expression, $.tuple_expression, $.arrow_function, $.cast_expression],
    [$.function_declaration, $.anonymous_function],
  ],

  supertypes: ($) => [
    $.declaration,
    $.statement,
    $.expression,
    $.literal,
  ],

  rules: {
    source_file: ($) => repeat(choice($.declaration, $.statement)),

    declaration: ($) => choice(
      $.import_declaration,
      $.export_declaration,
      $.extern_declaration,
      $.variable_declaration,
      $.function_declaration,
      $.iterator_declaration,
      $.class_declaration,
      $.structure_declaration,
    ),

    statement: ($) => choice(
      $.variable_declaration,
      $.assignment_statement,
      $.expression_statement,
      $.if_statement,
      $.while_statement,
      $.for_statement,
      $.break_statement,
      $.continue_statement,
      $.return_statement,
      $.try_statement,
      $.raise_statement,
      $.giveup_statement,
      $.yield_statement,
      $.block,
    ),

    comment: (_) => token(choice(
      seq('//', /[^\n]*/),
      seq('/*', /[^*]*\*+([^/*][^*]*\*+)*\//),
    )),

    identifier: (_) => /[A-Za-z_][A-Za-z0-9_]*/,

    module_path: ($) => seq($.identifier, repeat(seq('.', $.identifier))),
    qualified_name: ($) => seq($.identifier, repeat(seq('.', $.identifier))),

    import_declaration: ($) => choice(
      seq(
        'import',
        field('module', $.module_path),
        optional(seq('as', field('alias', $.identifier))),
        ';',
      ),
      seq(
        'from',
        field('module', $.module_path),
        field('mode', optional(choice('strict', 'loose'))),
        'import',
        field('items', choice('*', commaSep1($.identifier))),
        optional(seq('as', field('alias', $.identifier))),
        ';',
      ),
    ),

    export_declaration: ($) => seq(
      'export',
      field('items', commaSep1($.identifier)),
      ';',
    ),

    extern_declaration: ($) => seq(
      'extern',
      field('abi', $.string_literal),
      'def',
      'func',
      field('name', $.identifier),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      ';',
    ),

    variable_declaration: ($) => seq(
      field('kind', choice('let', 'const', 'global', 'local')),
      field('name', $.identifier),
      optional(seq(':', field('type', $.type_reference))),
      optional(seq('=', field('value', $.expression))),
      ';',
    ),

    function_declaration: ($) => seq(
      repeat($.annotation),
      optional('async'),
      'def',
      'func',
      field('name', $.identifier),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    iterator_declaration: ($) => seq(
      repeat($.annotation),
      'def',
      'iter',
      field('name', $.identifier),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    class_declaration: ($) => seq(
      repeat($.annotation),
      'def',
      'class',
      field('name', $.identifier),
      field('body', $.class_body),
    ),

    structure_declaration: ($) => seq(
      repeat($.annotation),
      'def',
      'structure',
      field('name', $.identifier),
      field('body', $.structure_body),
    ),

    class_body: ($) => seq(
      '{',
      repeat(choice($.field_declaration, $.method_declaration)),
      '}',
    ),

    structure_body: ($) => seq(
      '{',
      repeat(choice($.field_declaration, $.method_declaration)),
      '}',
    ),

    method_declaration: ($) => seq(
      repeat($.annotation),
      optional('async'),
      'def',
      'func',
      field('name', $.identifier),
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    field_declaration: ($) => seq(
      repeat($.annotation),
      field('kind', choice('let', 'const')),
      field('name', $.identifier),
      ':',
      field('type', $.type_reference),
      optional(seq('=', field('value', $.expression))),
      ';',
    ),

    annotation: ($) => seq('@', field('name', $.identifier)),

    parameter_list: ($) => seq(
      '(',
      optional(commaSep1($.parameter)),
      ')',
    ),

    parameter: ($) => seq(
      optional('...'),
      field('name', $.identifier),
      ':',
      field('type', $.type_reference),
      optional(seq('=', field('default', $.expression))),
    ),

    type_reference: ($) => seq(
      field('name', $.qualified_name),
      optional('?'),
    ),

    block: ($) => seq(
      '{',
      repeat($.statement),
      '}',
    ),

    if_statement: ($) => seq(
      'if',
      '(',
      field('condition', $.expression),
      ')',
      field('body', $.block),
      repeat($.elif_clause),
      optional($.else_clause),
    ),

    elif_clause: ($) => seq(
      'elif',
      '(',
      field('condition', $.expression),
      ')',
      field('body', $.block),
    ),

    else_clause: ($) => seq(
      'else',
      field('body', $.block),
    ),

    while_statement: ($) => seq(
      'while',
      '(',
      field('condition', $.expression),
      ')',
      field('body', $.block),
    ),

    for_statement: ($) => seq(
      'for',
      field('variable', $.identifier),
      'in',
      field('iterable', $.expression),
      'run',
      field('body', $.block),
    ),

    break_statement: (_) => seq('break', ';'),
    continue_statement: (_) => seq('continue', ';'),

    return_statement: ($) => seq(
      'return',
      optional(field('value', $.expression)),
      ';',
    ),

    try_statement: ($) => seq(
      'try',
      field('body', $.block),
      repeat($.except_clause),
      optional($.finally_clause),
    ),

    except_clause: ($) => seq(
      'except',
      '(',
      field('type', $.type_reference),
      optional(field('name', $.identifier)),
      ')',
      field('body', $.block),
    ),

    finally_clause: ($) => seq(
      'finally',
      field('body', $.block),
    ),

    raise_statement: ($) => seq('raise', field('value', $.expression), ';'),
    giveup_statement: ($) => seq('giveup', field('value', $.expression), ';'),
    yield_statement: ($) => seq('yield', field('value', $.expression), ';'),

    assignment_statement: ($) => seq(
      field('target', choice($.identifier, $.member_expression, $.subscript_expression)),
      '=',
      field('value', $.expression),
      ';',
    ),

    expression_statement: ($) => seq($.expression, ';'),

    expression: ($) => choice(
      $.cast_expression,
      $.anonymous_function,
      $.arrow_function,
      $.binary_expression,
      $.unary_expression,
      $.call_expression,
      $.subscript_expression,
      $.member_expression,
      $.new_expression,
      $.struct_literal,
      $.list_literal,
      $.tuple_expression,
      $.dict_literal,
      $.vector_literal,
      $.parenthesized_expression,
      $.literal,
      $.self_expression,
      $.identifier,
    ),

    anonymous_function: ($) => seq(
      optional('async'),
      'def',
      'func',
      field('parameters', $.parameter_list),
      optional(seq('->', field('return_type', $.type_reference))),
      field('body', $.block),
    ),

    arrow_function: ($) => seq(
      '(',
      optional(field('parameters', commaSep1($.arrow_parameter))),
      ')',
      '=>',
      field('body', $.expression),
    ),

    arrow_parameter: ($) => seq(
      field('name', $.identifier),
      optional(seq(':', field('type', $.type_reference))),
    ),

    parenthesized_expression: ($) => seq(
      '(',
      field('value', $.expression),
      ')',
    ),

    tuple_expression: ($) => choice(
      seq('(', field('first', $.expression), ',', ')'),
      seq('(', field('first', $.expression), ',', commaSep1($.expression), ')'),
    ),

    list_literal: ($) => seq(
      '[',
      optional(commaSep1($.expression)),
      ']',
    ),

    dict_literal: ($) => seq(
      '{',
      optional(commaSep1($.dict_entry)),
      '}',
    ),

    dict_entry: ($) => seq(
      field('key', $.expression),
      ':',
      field('value', $.expression),
    ),

    vector_literal: ($) => seq(
      'vector',
      '[',
      optional(commaSep1($.expression)),
      ']',
    ),

    new_expression: ($) => seq(
      'new',
      field('type', $.type_reference),
      '(',
      optional(field('arguments', $.argument_list)),
      ')',
    ),

    struct_literal: ($) => seq(
      field('type', $.identifier),
      field('body', $.struct_body),
    ),

    struct_body: ($) => seq(
      '{',
      optional(commaSep1($.struct_field)),
      '}',
    ),

    struct_field: ($) => seq(
      field('name', $.identifier),
      ':',
      field('value', $.expression),
    ),

    argument_list: ($) => commaSep1($.argument),

    argument: ($) => choice(
      seq(
        field('name', $.identifier),
        '=',
        field('value', $.expression),
      ),
      seq('...', field('value', $.expression)),
      field('value', $.expression),
    ),

    slice_or_index: ($) => choice(
      $.expression,
      seq(
        optional(field('start', $.expression)),
        ':',
        optional(field('end', $.expression)),
        optional(seq(':', optional(field('step', $.expression)))),
      ),
    ),

    call_expression: ($) => prec.left(PREC.call, seq(
      field('function', $.expression),
      '(',
      optional(field('arguments', $.argument_list)),
      ')',
    )),

    subscript_expression: ($) => prec.left(PREC.call, seq(
      field('object', $.expression),
      '[',
      field('index', $.slice_or_index),
      ']',
    )),

    member_expression: ($) => prec.left(PREC.call, seq(
      field('object', $.expression),
      '.',
      field('property', $.identifier),
    )),

    unary_expression: ($) => prec.right(PREC.unary, seq(
      choice('!', 'not', '~', '-', 'await'),
      field('operand', $.expression),
    )),

    binary_expression: ($) => choice(
      prec.left(PREC.logical_or, seq(field('left', $.expression), choice('||', 'or'), field('right', $.expression))),
      prec.left(PREC.logical_and, seq(field('left', $.expression), choice('&&', 'and'), field('right', $.expression))),
      prec.left(PREC.equality, seq(field('left', $.expression), choice('==', '!=', '==='), field('right', $.expression))),
      prec.left(PREC.compare, seq(field('left', $.expression), choice('<', '>', '<=', '>='), field('right', $.expression))),
      prec.left(PREC.bit_or, seq(field('left', $.expression), '|', field('right', $.expression))),
      prec.left(PREC.bit_xor, seq(field('left', $.expression), '^^', field('right', $.expression))),
      prec.left(PREC.bit_and, seq(field('left', $.expression), '&', field('right', $.expression))),
      prec.left(PREC.shift, seq(field('left', $.expression), choice('<<', '>>'), field('right', $.expression))),
      prec.left(PREC.additive, seq(field('left', $.expression), choice('+', '-'), field('right', $.expression))),
      prec.left(PREC.multiplicative, seq(field('left', $.expression), choice('*', '/', '%'), field('right', $.expression))),
      prec.right(PREC.power, seq(field('left', $.expression), '^', field('right', $.expression))),
    ),

    cast_expression: ($) => prec.right(PREC.cast, seq(
      '(',
      field('type', $.type_reference),
      ')',
      '(',
      field('value', $.expression),
      ')',
    )),

    literal: ($) => choice(
      $.high_precision_literal,
      $.float_literal,
      $.integer_literal,
      $.char_literal,
      $.string_literal,
      $.true_literal,
      $.false_literal,
      $.none_literal,
    ),

    integer_literal: (_) => token(choice(
      /0[bB][01_]+(?:[iu][0-9]+)?/,
      /0[xX][0-9a-fA-F_]+(?:[iu][0-9]+)?/,
      /\d[\d_]*(?:[iu][0-9]+)?/,
    )),

    float_literal: (_) => token(choice(
      /\d[\d_]*\.\d[\d_]*(?:[eE][+-]?\d+)?(?:f[0-9]+|d[0-9]+)?/,
      /\d[\d_]*(?:[eE][+-]?\d+)(?:f[0-9]+|d[0-9]+)?/,
    )),

    high_precision_literal: (_) => token(/\d[\d_]*\.\d[\d_]*h[0-9]+/),

    char_literal: (_) => token(seq("'", choice(/\\./, /[^'\\\n]/), "'")),
    string_literal: (_) => token(seq('"', repeat(choice(/[^"\\]/, /\\./)), '"')),

    true_literal: (_) => 'true',
    false_literal: (_) => 'false',
    none_literal: (_) => 'none',
    self_expression: (_) => 'self',
  },
});
